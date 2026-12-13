/* ===========================================================================
   Retro Bowl mod: PLAYABLE DEFENSE  (loaded right after RetroBowl.js)

   When the CPU has the ball the game normally simulates its drive with text
   banners over an empty field. This plays that drive for real instead:
     - you call a defense (coverage, blitzes), adjustments and a disguise,
     - every defender gets a blue ring before the snap; tap/click the one you
       want and his ring turns red,
     - computer: WASD (or arrows) to move, Space to dive, E to switch player;
       phone / iPad: your defender runs to wherever your finger is, double-tap
       to dive, tap another defender to switch,
     - the CPU offense picks plays by down, distance, field, clock and score,
       reads the look you show before the snap, throws hot against blitzes,
       goes through progressions, throws with lead, scrambles, and its ball
       carriers juke and break tackles. It also notices if you blitz a lot.
   When the drive ends (TD, field goal try, punt, turnover, end of quarter)
   the result is handed back to the game's own drive code, so scoring, PATs,
   kickoffs and the scoreboard all work the normal way.

   Also here: red stars over the CPU's star defenders while you're on offense
   (offense stars keep the game's yellow star).

   Hooks, all by wrapping functions the game calls by name:
     _1E1  the match flow (CPU drive starts here)      _xG1  called every frame while the CPU has the ball
     _yJ1  tap-to-skip of the drive text                _sb2  the field picture (players are drawn after it)
     _7g1  a player's team colours (red stars)
   =========================================================================== */
(function () {
    "use strict";
    var W = window;
    if (typeof W._1E1 !== "function" || typeof W._sb2 !== "function" || typeof W._xG1 !== "function") return;

    /* ---------- field (room units): 20 per yard along the field, the width is squeezed ---------- */
    var YD = 20, MID = 1300, TOP = 150, BOT = 452, CY = 301, ROOMW = 2600;
    var POSN = { 1: "QB", 2: "RB", 3: "TE", 4: "WR", 5: "OL", 6: "DL", 7: "LB", 8: "CB", 9: "S", 10: "K" };
    var SPR = { stand: 31, standBall: 32, qbWalk: 34, qbAim: 36, qbThrow: 37, run: 39, runBall: 40, getup: 42, catchJ: 47,
                fall: 54, fallBall: 56, dive: 58, diveBall: 59, celebrate: 67, star: 75, ball: 4, slide: 263 };

    var D = W.RB_DEF = { S: null, simDrive: -99, resume: null, ticking: false, err: null, log: [], auto: false, speed: 1,
                         stats: { plays: 0, pass: 0, comp: 0, int: 0, sack: 0, run: 0, passYds: 0, runYds: 0, td: 0, drives: 0, fg: 0, punt: 0, downs: 0, to: 0, scr: 0, yds: [] },
                         tend: { calls: 0, blitz: 0, man: 0, zone: 0, deep: 0 }, debug: {} };
    var S = null;

    function clamp(v, a, b) { return v < a ? a : (v > b ? b : v); }
    function rnd(a, b) { return a + Math.random() * (b - a); }
    function dist(a, b) { var dx = a.x - b.x, dy = a.y - b.y; return Math.sqrt(dx * dx + dy * dy); }
    function hyp(x, y) { return Math.sqrt(x * x + y * y); }
    function chance(p) { return Math.random() < p; }
    function pickW(list) { var t = 0, i; for (i = 0; i < list.length; i++) t += list[i][1]; var r = Math.random() * t; for (i = 0; i < list.length; i++) { r -= list[i][1]; if (r <= 0) return list[i][0]; } return list[0][0]; }
    function say(s) { D.log.push(s); if (D.log.length > 80) D.log.shift(); }
    function bgr(hex) { var n = parseInt(hex.slice(1), 16); return ((n & 255) << 16) | (n & 0xff00) | ((n >> 16) & 255); }
    function rating(e) { try { return rbEntryRating(e); } catch (x) { return 5; } }

    /* ======================================================================
       Rosters, uniforms
       ====================================================================== */
    function teamUid(c, i) { try { return _5n(c._My[i], "uid"); } catch (x) { return -1; } }
    function teamName(c, i) { try { return String(_5n(c._My[i], "name")); } catch (x) { return "CPU"; } }
    function rosterFor(uid, g) {
        try {                                                    // your own team: the players you actually have
            if (g && uid == g._Er && g._sp) {
                var n = _1n(g._sp), out = [];
                for (var i = 0; i < n; i++) {
                    var p = _4n(g._sp, i), cond = +_5n(p, "condition");
                    if (cond === cond && cond <= 0) continue;   // injured
                    out.push([+_5n(p, "position"), String(_5n(p, "fname") || ""), String(_5n(p, "lname") || ""),
                        +_5n(p, "skill") || 5, +_5n(p, "speed") || 5, +_5n(p, "strength") || 5, +_5n(p, "stamina") || 5,
                        [+_5n(p, "skin") || 0, 0, 0], 25, p]);
                }
                var defs = 0;
                for (var j = 0; j < out.length; j++) if (out[j][0] >= 6 && out[j][0] <= 9) defs++;
                if (defs >= 8) return out;
            }
        } catch (x) { }
        return (W.RB_ROSTERS && RB_ROSTERS[String(uid)]) || [];
    }
    function pickPos(list, pos, n) {
        var out = [];
        for (var i = 0; i < list.length && out.length < n; i++) if (list[i][0] === pos) out.push(list[i]);
        while (out.length < n) out.push([pos, "", "", 4, 5, 5, 5, [1, 0, 0], 25]);
        return out;
    }
    var SET1 = ["_Af1", "_y32", "_Bf1", "_Cf1", "_Df1", "_Ef1", "_z32", "_A32", "_B32"];
    var SET2 = ["_Ff1", "_D32", "_Gf1", "_Hf1", "_If1", "_Jf1", "_E32", "_F32", "_G32"];
    var KITF = ["_Ur", "_8g1", "_er", "_9g1", "_5s", "_ag1", "_bg1", "_cg1", "_dg1"];
    var SKIN = [[0.93, 0.76, 0.6], [0.73, 0.53, 0.34], [0.36, 0.2, 0.14]];
    function makeKit(g, userSide, skin) {
        var set = ((g._of1 == 0) === userSide) ? SET2 : SET1;      // same choice the game makes for its own players
        var k = { x: 0, y: 0, _hg1: [0, 0, 0] };
        for (var i = 0; i < 9; i++) k[KITF[i]] = g[set[i]];
        var t = SKIN[clamp(skin | 0, 0, 2)];
        k._eg1 = t[0]; k._fg1 = t[1]; k._gg1 = t[2];
        try {
            var col = _Zx1(k, k, skin | 0);
            var r = __x1(col) / 255, gg = _0y1(col) / 255, b = _1y1(col) / 255;
            if (r === r && gg === gg && b === b) { k._eg1 = r; k._fg1 = gg; k._gg1 = b; }
        } catch (x) { }
        return k;
    }
    function mkP(side, role, e, kit) {
        return { side: side, role: role, pos: POSN[e[0]] || role, e: e,
            name: (e[1] ? e[1].charAt(0) + ". " : "") + (e[2] || role),
            spd: e[4], str: e[5], skl: e[3], star: rating(e) >= 9,
            vmax: 150 + e[4] * 7, kit: kit,
            x: 0, y: 0, vx: 0, vy: 0, dvx: 0, dvy: 0, face: 1, at: 0, z: 0,
            down: 0, stum: 0, dive: 0, eng: null, engT: 0, shedCd: 0, tackCd: 0, jukeT: 0, jukeCd: 0, slow: 0,
            a: null, route: null, ri: 0, hist: [], frame0: 0, anim: "" };
    }

    /* ======================================================================
       Playbooks
       ====================================================================== */
    var DPLAYS = [
        { k: "c2", n: "COVER 2", t: "ZONE", d: "Two safeties split the deep field, corners squat in the flats. Takes away outside throws; the seams are soft.", look: { hi: 2 } },
        { k: "c3", n: "COVER 3", t: "ZONE", d: "Corners and the free safety take deep thirds, four sit underneath. A solid all-round call.", look: { hi: 1 } },
        { k: "c4", n: "QUARTERS", t: "ZONE", d: "Four deep, three underneath. Kills the deep ball, gives up short completions.", look: { hi: 2 } },
        { k: "c1", n: "COVER 1", t: "MAN", d: "Man coverage across the board, a free safety deep and a robber in the middle.", look: { hi: 1 } },
        { k: "c0", n: "COVER 0 BLITZ", t: "BLITZ", d: "Six rush, man everywhere, nobody deep. Get home fast or give up a big play.", look: { hi: 0, blitz: true } },
        { k: "fz", n: "FIRE ZONE", t: "BLITZ", d: "A linebacker and the strong safety blitz while an end drops to the flat. Three deep, three under.", look: { hi: 1, blitz: true } },
        { k: "nb", n: "NICKEL BLITZ", t: "BLITZ", d: "The slot defender comes off the edge. Man coverage with one safety deep.", look: { hi: 1 } },
        { k: "rs", n: "RUN STOP", t: "RUN", d: "Safeties down, linebackers attack the line at the snap. Built for short yardage; risky against play action.", look: { hi: 0 } }
    ];
    var DMAP = {}; DPLAYS.forEach(function (p) { DMAP[p.k] = p; });
    var ADJ = [
        { k: "cov", n: "COVERAGE", o: [["press", "PRESS"], ["norm", "NORMAL"], ["off", "OFF"]] },
        { k: "rush", n: "PASS RUSH", o: [["contain", "CONTAIN"], ["norm", "NORMAL"], ["crash", "CRASH"]] },
        { k: "spy", n: "SPY THE QB", o: [[false, "OFF"], [true, "ON"]] }
    ];
    var DISG = [["none", "NONE"], ["blitz", "SHOW BLITZ"], ["2high", "SHOW 2-HIGH"], ["press", "SHOW PRESS"]];

    /* routes: [yards downfield, sideways units (+ = toward his sideline, - = toward the middle)] */
    var ROUTES = {
        go: [[1, 0], [45, 0]], seam: [[1, 0], [7, -10], [45, -16]], post: [[11, 0], [32, -130]],
        corner: [[11, 0], [21, 100]], slant: [[2, 0], [13, -140]], quickout: [[4, 0], [4, 120]],
        out: [[10, 0], [10, 150]], dig: [[12, 0], [12, -200]], curl: [[11, 0], [9, -14]],
        hitch: [[6, 0], [5, 0]], flat: [[1, 40], [3, 160]], check: [[2, 32], [4, 42]],
        wheel: [[1, 60], [4, 135], [32, 135]], drag: [[2, -10], [4, -260]], screen: [[-2, 85], [-1.5, 100]]
    };
    var SITS = { curl: 1, hitch: 1, check: 1, screen: 1 };
    var QUICK = { slant: 1, hitch: 1, quickout: 1, flat: 1, drag: 1, check: 1, screen: 1 };
    var OPLAYS = {
        slants: { type: "pass", n: "Quick Slants", form: ["gun2x2", "gunTrips", "single"], r: { WR1: "slant", WR2: "slant", WR3: "quickout", TE: "hitch", RB: "check" }, prog: ["WR2", "WR1", "WR3", "TE", "RB"], drop: 3 },
        smash: { type: "pass", n: "Smash", form: ["gun2x2", "single"], r: { WR1: "hitch", WR2: "hitch", WR3: "corner", TE: "corner", RB: "flat" }, prog: ["WR3", "WR1", "TE", "WR2", "RB"], drop: 5 },
        verts: { type: "pass", n: "Four Verticals", form: ["gun2x2", "gunTrips"], r: { WR1: "go", WR2: "go", WR3: "seam", TE: "seam", RB: "check" }, prog: ["WR3", "TE", "WR1", "WR2", "RB"], drop: 5, deep: true },
        mesh: { type: "pass", n: "Mesh", form: ["gun2x2", "gunTrips"], r: { WR1: "corner", WR2: "dig", WR3: "drag", TE: "drag", RB: "wheel" }, prog: ["WR3", "TE", "WR2", "WR1", "RB"], drop: 3 },
        flood: { type: "pass", n: "Flood", form: ["gunTrips", "single"], r: { WR1: "post", WR2: "go", WR3: "out", TE: "flat", RB: "block" }, prog: ["WR3", "TE", "WR2", "WR1"], drop: 5 },
        dagger: { type: "pass", n: "Dagger", form: ["gun2x2", "gunTrips"], r: { WR1: "go", WR2: "dig", WR3: "seam", TE: "curl", RB: "flat" }, prog: ["WR2", "WR3", "TE", "RB", "WR1"], drop: 5 },
        pa: { type: "pass", n: "Play Action Shot", form: ["single", "heavy"], r: { WR1: "post", WR2: "corner", WR3: "drag", TE: "flat", RB: "fake" }, prog: ["WR1", "WR2", "WR3", "TE"], drop: 7, pa: true, deep: true },
        screen: { type: "pass", n: "RB Screen", form: ["gun2x2", "single"], r: { WR1: "block", WR2: "block", WR3: "block", TE: "flat", RB: "screen" }, prog: ["RB", "TE"], drop: 5, screen: true },
        inside: { type: "run", n: "Inside Zone", form: ["single", "gun2x2", "heavy"], gap: 0 },
        outside: { type: "run", n: "Outside Zone", form: ["single", "gunTrips"], gap: 1 },
        draw: { type: "run", n: "Draw", form: ["gun2x2", "gunTrips"], gap: 0, draw: true },
        sneak: { type: "run", n: "QB Sneak", form: ["heavy"], gap: 0, qb: true }
    };

    /* ======================================================================
       Drive start / end
       ====================================================================== */
    function enabled(c) {
        try {
            var g = _Jm(c, c, 92);
            if (g._LF) return false;                                 // practice
            if (_4C(c, c)) return false;                             // the game is simming everything
            if (_5n(c._My[c._Mo ? 1 : 0], "uid") == g._Er) return false;   // that's your own team
            var cur = (typeof rbSetCur === "function") ? rbSetCur() : {};
            return cur.def !== false;
        } catch (x) { return false; }
    }
    function cam() { return _Vo._G52[0]; }

    function startDrive(c) {
        var g = _Jm(c, c, 92);
        var offI = c._Mo ? 1 : 0, defI = offI ? 0 : 1;
        var offUid = teamUid(c, offI), defUid = teamUid(c, defI);
        var offR = rosterFor(offUid, g), defR = rosterFor(defUid, g);
        var userDefends = defI == c._No;
        S = D.S = {
            c: c, g: g, offI: offI, defI: defI, offUid: offUid, defUid: defUid,
            offName: teamName(c, offI), defName: teamName(c, defI),
            spot: clamp(+c._r11 || -15, -49, 49), down: 1, togo: 10, by: 301, aE1: c._aE1,
            phase: "intro", t: 0, clockAcc: 0, plays: 0, user: null, msgT: 0,
            call: D.lastCall || { play: "c3", adj: { cov: "norm", rush: "norm", spy: false }, dis: "none" },
            O: {}, Dn: {}, OL: [], DL: [], all: [], ball: null, off: null,
            cam0: null, camX: 0, camY: 0, vw: 768, vh: 432
        };
        // carry on from where the quarter ended
        var R = D.resume;
        if (R && R.aE1 === c._aE1 && R.Mo === c._Mo) { S.down = R.down; S.togo = R.togo; S.spot = clamp(+c._r11, -49, 49); }
        D.resume = null;
        // players
        var kO = function (e) { return makeKit(g, !userDefends, e[7] ? e[7][0] : 1); };
        var kD = function (e) { return makeKit(g, userDefends, e[7] ? e[7][0] : 1); };
        var qb = pickPos(offR, 1, 1)[0], rb = pickPos(offR, 2, 1)[0], te = pickPos(offR, 3, 1)[0];
        var wr = pickPos(offR, 4, 3), ol = pickPos(offR, 5, 5);
        var dl = pickPos(defR, 6, 4), lb = pickPos(defR, 7, 3), cb = pickPos(defR, 8, 2), sf = pickPos(defR, 9, 2);
        var add = function (side, role, e, kit) { var p = mkP(side, role, e, kit); (side === "O" ? S.O : S.Dn)[role] = p; S.all.push(p); return p; };
        add("O", "QB", qb, kO(qb)); add("O", "RB", rb, kO(rb)); add("O", "TE", te, kO(te));
        add("O", "WR1", wr[0], kO(wr[0])); add("O", "WR2", wr[1], kO(wr[1])); add("O", "WR3", wr[2], kO(wr[2]));
        ["LT", "LG", "C", "RG", "RT"].forEach(function (r, i) { S.OL.push(add("O", r, ol[i], kO(ol[i]))); });
        // the best edge rushers play end
        dl.sort(function (a, b) { return (b[4] + b[3]) - (a[4] + a[3]); });
        ["DE1", "DE2", "DT1", "DT2"].forEach(function (r, i) { S.DL.push(add("D", r, dl[i], kD(dl[i]))); });
        ["WLB", "MLB", "SLB"].forEach(function (r, i) { add("D", r, lb[i], kD(lb[i])); });
        add("D", "CB1", cb[0], kD(cb[0])); add("D", "CB2", cb[1], kD(cb[1]));
        add("D", "FS", sf[0], kD(sf[0])); add("D", "SS", sf[1], kD(sf[1]));
        S.userDefends = userDefends;
        // camera
        var cm = cam();
        S.cam0 = [_T52(cm), _V52(cm), _I52(cm), _K52(cm)];
        c._mE1 = "";
        say("drive start " + S.offName + " spot " + S.spot + " " + S.down + "&" + S.togo);
        ui(); uiBanner(S.offName.toUpperCase() + " BALL", "YOUR DEFENSE IS UP", 1.8);
        setupPlay();
        camFollow(true);
        return true;
    }

    /* hand the drive back to the game */
    function endDrive(kind, info) {
        var c = S.c;
        info = info || {};
        say("drive end: " + kind + " spot " + S.spot);
        D.stats.drives++; if (kind === "fg") D.stats.fg++; if (kind === "punt") D.stats.punt++; if (kind === "downs") D.stats.downs++;
        var cm = cam();
        uiHide();
        var spot = clamp(Math.round(S.spot), -49, 49);
        S = D.S = null;
        c._mE1 = "";
        c._Oo = 1; c._ky = 10;
        try {
            switch (kind) {
                case "td": c._r11 = 50; c._vE1 = 0; c._3C = 9; o1E1(c, c); break;
                case "fg": c._r11 = spot; c._3C = 6; o1E1(c, c); break;
                case "punt": c._r11 = spot; c._3C = 5; o1E1(c, c); break;
                case "downs": c._r11 = spot; c._Oo = 5; c._3C = 22; o1E1(c, c); break;
                case "turnover":                                    // you have the ball where the return ended
                    c._r11 = spot; _oE1(c, c); o1E1(c, c); break;
                case "pick6":
                    c._Mo = c._No; c._r11 = 50; c._vE1 = 0; c._3C = 9; o1E1(c, c); break;
                case "safety":
                    c._fE1[c._No] = (+c._fE1[c._No] || 0) + 2;
                    c._r11 = -30; c._3C = 5; o1E1(c, c); break;
                case "quarter":
                    D.resume = { aE1: c._aE1, Mo: c._Mo, down: info.down, togo: info.togo };
                    c._r11 = spot; c._3C = 2; o1E1(c, c); break;
                case "sim": default:
                    D.simDrive = c._aE1; c._r11 = spot; c._3C = 4; o1E1(c, c); break;
            }
        } catch (err) {
            D.err = "endDrive " + kind + ": " + err; console.log("[RB def] " + D.err);
        }
    }
    function bail(err) {
        D.err = String(err && err.stack || err); console.log("[RB def] error, handing the drive back to the game: " + D.err);
        try { if (S) endDrive("sim"); } catch (x) { S = D.S = null; }
    }

    /* ======================================================================
       Play setup
       ====================================================================== */
    function losX() { return MID + S.d * S.spot * YD; }
    function spotX(sp) { return MID + S.d * sp * YD; }
    function fx(yards) { return losX() + S.d * yards * YD; }           // + = downfield for the offense
    function put(p, yards, y) { p.x = fx(yards); p.y = clamp(y, TOP + 6, BOT - 6); p.vx = p.vy = p.dvx = p.dvy = 0; }
    function depthOf(p) { return (p.x - losX()) * S.d / YD; }           // yards past the line (offense view)

    function setupPlay() {
        var c = S.c;
        S.d = -(+c._uW || 1) >= 0 ? 1 : -1;                              // the CPU attacks the other way from you
        S.phase = "presnap0"; S.t = 0;
        S.ball = { st: "held", h: null, x: 0, y: 0, z: 0, t: 0, T: 0, tx: 0, ty: 0, sx: 0, sy: 0, peak: 0, tgt: null, by: null };
        S.all.forEach(function (p) {
            p.down = 0; p.stum = 0; p.dive = 0; p.eng = null; p.engT = 0; p.tackCd = 0; p.jukeT = 0; p.jukeCd = 0; p.slow = 0;
            p.a = null; p.route = null; p.ri = 0; p.hist = []; p.z = 0; p.anim = ""; p.at = 0; p.shedCd = 0; p.bite = 0;
        });
        S.user = null; S.res = null; S.thrown = false; S.caught = false; S.runSeen = false; S.past = false;
        S.off = chooseOffense();
        alignOffense(S.off.form);
        S.call = JSON.parse(JSON.stringify(D.lastCall || S.call));
        alignDefense(lookFor(S.call));
        c._Oo = S.down; c._ky = S.togo;
        S.ball.h = S.O.C; S.ball.x = S.O.C.x; S.ball.y = S.O.C.y;
    }

    function alignOffense(form) {
        var O = S.O, by = S.by;
        var wide = function (s) { return clamp(by + s * 132, TOP + 22, BOT - 22); };
        var slot = function (s) { return clamp(by + s * 80, TOP + 42, BOT - 42); };
        var ss = S.strong = (by < CY ? 1 : -1);                         // the wide side of the field
        put(O.LT, -1, by - 30 * ss); put(O.LG, -1, by - 15 * ss); put(O.C, -0.6, by); put(O.RG, -1, by + 15 * ss); put(O.RT, -1, by + 30 * ss);
        put(O.WR1, -1, wide(-1)); put(O.WR2, -1, wide(1));
        switch (form) {
            case "gunTrips":
                put(O.QB, -5, by); put(O.RB, -5, by - ss * 24);
                put(O.WR3, -1, slot(ss)); put(O.TE, -1, by + ss * 46);
                if (ss > 0) put(O.WR2, -1, wide(1)); else put(O.WR1, -1, wide(-1));
                break;
            case "single":
                put(O.QB, -1.4, by); put(O.RB, -6.5, by);
                put(O.WR3, -1, slot(-ss)); put(O.TE, -1, by + ss * 46);
                break;
            case "heavy":
                put(O.QB, -1.4, by); put(O.RB, -6, by);
                put(O.TE, -1, by + ss * 46); put(O.WR3, -1, by - ss * 50);
                put(O.WR1, -1, clamp(by - 104, TOP + 20, BOT - 20)); put(O.WR2, -1, clamp(by + 104, TOP + 20, BOT - 20));
                break;
            default:   // gun2x2
                put(O.QB, -5, by); put(O.RB, -5, by + ss * 24);
                put(O.WR3, -1, slot(-ss)); put(O.TE, -1, by + ss * 46);
        }
        S.all.forEach(function (p) { if (p.side === "O") { p.face = S.d; p.frame0 = (p.role === "QB") ? 2 : (/LT|LG|^C$|RG|RT/.test(p.role) ? 1 : 0); } });
        S.form = form;
    }

    /* the look the defense shows before the snap */
    function lookFor(call) {
        var base = DMAP[call.play].look, L = { hi: base.hi, blitz: !!base.blitz, press: call.adj.cov === "press" };
        if (call.dis === "blitz") L.blitz = true;
        if (call.dis === "2high") { L.hi = 2; L.blitz = false; }
        if (call.dis === "press") { L.press = true; L.hi = Math.min(L.hi, 1); }
        return L;
    }
    function put2(p, yards, y) { put(p, yards, y); p.face = -S.d; p.frame0 = /^D[ET]/.test(p.role) ? 1 : 0; }
    function alignDefense(L) {
        var Dd = S.Dn, O = S.O, by = S.by, cov = S.call.adj.cov;
        put2(Dd.DE1, 1, by - 46); put2(Dd.DT1, 1, by - 13); put2(Dd.DT2, 1, by + 13); put2(Dd.DE2, 1, by + 46);
        var cbd = L.press ? 1.2 : (cov === "off" ? 8 : 5.5);
        put2(Dd.CB1, cbd, O.WR1.y + 7); put2(Dd.CB2, cbd, O.WR2.y - 7);
        put2(Dd.WLB, 4.5, by - 40); put2(Dd.MLB, 5, by); put2(Dd.SLB, 4.5, by + 40);
        var slotSide = O.WR3.y < by ? -1 : 1;
        if (L.hi === 2) {
            put2(Dd.FS, 13, CY - 88); put2(Dd.SS, 13, CY + 88);
            put2(slotSide < 0 ? Dd.WLB : Dd.SLB, 4, O.WR3.y - slotSide * 8);   // a backer walks out over the slot
        } else if (L.hi === 1) {
            put2(Dd.FS, 14, CY); put2(Dd.SS, 6, O.WR3.y - slotSide * 6);
        } else {
            put2(Dd.FS, 6.5, O.WR3.y - slotSide * 6); put2(Dd.SS, 5.5, O.TE.y + (O.TE.y < by ? -6 : 6));
        }
        if (L.blitz) {
            put2(Dd.WLB, 1.8, by - 24); put2(Dd.SLB, 1.8, by + 24); put2(Dd.MLB, 3, by);
            if (L.hi < 2) put2(Dd.SS, 2.5, by + (O.TE.y < by ? -62 : 62));
        }
        if (S.call.play === "rs") { put2(Dd.WLB, 3.5, by - 30); put2(Dd.MLB, 3.8, by); put2(Dd.SLB, 3.5, by + 30); }
        S.shown = L;
    }

    /* what the QB sees before the snap (from where the defenders actually stand) */
    function readLook() {
        var deep = 0, box = 0, press = 0, by = S.by;
        ["WLB", "MLB", "SLB", "CB1", "CB2", "FS", "SS"].forEach(function (r) {
            var p = S.Dn[r], dd = depthOf(p);
            if (dd > 10) deep++;
            if (dd < 3.2 && Math.abs(p.y - by) < 75) box++;
            if (/CB/.test(r) && dd < 2.2) press++;
        });
        return { hi: Math.min(2, deep), blitz: box >= 2, press: press >= 1 };
    }

    /* ======================================================================
       CPU offense: play calling
       ====================================================================== */
    function score(i) { return +S.c._fE1[i] || 0; }
    function clockSecs() { return (+S.c._yt1 || 0) * 60 + (+S.c._zt1 || 0); }
    function chooseOffense() {
        var dn = S.down, tg = S.togo, sp = S.spot, q = +S.c._rV || 1, secs = clockSecs();
        var diff = score(S.offI) - score(S.defI);
        var T = D.tend, blitzy = T.calls >= 4 && T.blitz / T.calls > 0.4, manny = T.calls >= 4 && T.man / T.calls > 0.45;
        var hurry = (q === 2 || q >= 4) && secs < 100 && (diff <= 0 || q === 2);
        var milk = q >= 4 && diff > 0 && secs < 260;
        var pRun = 0.46;
        if (tg >= 8) pRun = 0.24;
        if (tg <= 2) pRun = 0.62;
        if (dn === 3 && tg >= 4) pRun = 0.1;
        if (dn === 4) pRun = tg <= 1 ? 0.6 : 0.15;
        if (hurry) pRun = 0.07;
        if (milk) pRun = 0.78;
        var k;
        if (sp >= 48 && tg <= 2 && chance(0.4)) k = "sneak";
        else if (chance(pRun)) k = pickW([["inside", 0.45], ["outside", 0.35], ["draw", tg >= 6 || blitzy ? 0.35 : 0.12]]);
        else if (tg <= 4) k = pickW([["slants", 0.3], ["mesh", manny ? 0.4 : 0.22], ["smash", 0.2], ["screen", blitzy ? 0.3 : 0.08], ["flood", 0.14]]);
        else if (tg <= 9) k = pickW([["smash", 0.2], ["dagger", 0.24], ["flood", 0.2], ["mesh", manny ? 0.3 : 0.14], ["pa", pRun > 0.4 ? 0.14 : 0.06], ["screen", blitzy ? 0.25 : 0.08], ["slants", blitzy ? 0.2 : 0.06]]);
        else k = pickW([["verts", 0.3], ["dagger", 0.24], ["flood", 0.18], ["pa", 0.08], ["screen", blitzy ? 0.28 : 0.1]]);
        if (sp >= 38 && k === "verts") k = "smash";                       // red zone: no room for four verticals
        if (D.forceOff && OPLAYS[D.forceOff]) k = D.forceOff;
        var P = OPLAYS[k];
        return { k: k, P: P, form: P.form[(Math.random() * P.form.length) | 0], hurry: hurry, milk: milk };
    }

    /* fourth down: kick, punt or go */
    function fourthDown() {
        var sp = S.spot, tg = S.togo, q = +S.c._rV || 1, secs = clockSecs();
        var diff = score(S.offI) - score(S.defI);
        var desperate = q >= 4 && secs < 180 && diff < 0 && !(sp >= 15 && diff >= -3);
        if (desperate) return "go";
        if (sp >= 15) return (tg <= 1 && sp >= 44 && chance(0.4)) ? "go" : "fg";
        if (tg <= 1 && sp >= -5 && chance(0.55)) return "go";
        if (tg <= 2 && sp >= 5 && chance(0.4)) return "go";
        return "punt";
    }

    /* ======================================================================
       The snap: assignments
       ====================================================================== */
    function snap() {
        var O = S.O, Dn = S.Dn, P = S.off.P;
        S.phase = "live"; S.t = 0; S.plays++;
        S.shownRead = readLook();
        var real = DMAP[S.call.play].look;
        S.fooled = S.call.dis !== "none" && (S.shownRead.blitz !== !!real.blitz || S.shownRead.hi !== real.hi);
        // audibles: the QB checks into something better for the look he sees
        var qs = O.QB.skl;
        if (S.shownRead.blitz && P.type === "pass" && !QUICK[P.r[P.prog[0]]] && chance(0.25 + qs * 0.05)) { S.off.k = "slants"; S.off.P = OPLAYS.slants; S.audible = "HOT ROUTE"; }
        else if (S.shownRead.blitz && P.type === "run" && chance(0.15 + qs * 0.03)) { S.off.k = "screen"; S.off.P = OPLAYS.screen; S.audible = "AUDIBLE: SCREEN"; }
        else if (!S.shownRead.blitz && S.shownRead.hi === 2 && P.type === "pass" && S.togo <= 3 && chance(0.2 + qs * 0.02)) { S.off.k = "inside"; S.off.P = OPLAYS.inside; S.audible = "AUDIBLE: RUN"; }
        else S.audible = "";
        P = S.off.P;
        // tendencies (the CPU learns what you like to call)
        var T = D.tend, dp = DMAP[S.call.play];
        T.calls++; if (dp.t === "BLITZ") T.blitz++; if (dp.t === "MAN" || S.call.play === "c0" || S.call.play === "nb") T.man++; if (dp.t === "ZONE") T.zone++;
        D.lastCall = JSON.parse(JSON.stringify(S.call));
        // offense jobs
        var hot = S.shownRead.blitz;
        S.qb = { mode: "drop", readI: 0, readT: 0, dropT: P.drop === 3 ? 0.5 : (P.drop === 5 ? 0.8 : 1.1), held: 0, faked: false,
                 handT: P.type === "run" ? (S.form === "gun2x2" || S.form === "gunTrips" ? 0.3 : 0.42) : -1,
                 recog: 0.25 + (10 - qs) * 0.07, scramble: false, prog: (P.prog || []).slice() };
        if (hot && P.type === "pass" && !P.screen) {                // hot: quickest route first, RB stays in
            S.qb.prog.sort(function (a, b) { return (QUICK[P.r[b]] ? 1 : 0) - (QUICK[P.r[a]] ? 1 : 0); });
            S.qb.dropT = Math.min(S.qb.dropT, 0.55);
        }
        ["WR1", "WR2", "WR3", "TE", "RB"].forEach(function (r) {
            var p = O[r], rt = P.type === "pass" ? P.r[r] : (r === "RB" ? null : (r === "TE" ? "block" : "block"));
            if (r === "RB" && hot && P.type === "pass" && rt !== "screen") rt = "block";
            if (P.type === "run" && /WR/.test(r)) rt = "stalk";
            if (P.type === "run" && r === "TE") rt = "runblock";
            p.a = { t: rt || "carry" };
            if (ROUTES[rt]) {
                var side = p.y >= S.by ? 1 : -1;
                if (r === "RB") side = S.strong;
                p.route = ROUTES[rt].map(function (w) { return { x: p.x + S.d * w[0] * YD, y: clamp(p.y + side * w[1], TOP + 14, BOT - 14) }; });
                p.ri = 0; p.sit = !!SITS[rt];
            }
        });
        if (P.type === "run") {
            var car = P.qb ? O.QB : O.RB;
            S.qb.carrier = car;
            var gapY = S.by + (P.gap ? S.strong * 72 : S.strong * 14 * (chance(0.5) ? 1 : -1));
            S.runGapY = gapY;
            O.RB.a = { t: P.qb ? "lead" : "mesh" };
        }
        S.OL.forEach(function (p) { p.a = { t: P.type === "run" ? "runblock" : (P.screen ? "screenblock" : "pass") }; });
        if (P.pa) O.RB.a = { t: "fake" };
        // defense jobs
        assignDefense();
        // press jams at the line
        ["CB1", "CB2"].forEach(function (r) {
            var cb = Dn[r], wr = r === "CB1" ? O.WR1 : O.WR2;
            if (depthOf(cb) < 2 && dist(cb, wr) < 70) {
                var win = (cb.str + cb.skl + rnd(0, 6)) - (wr.str + wr.skl * 0.5 + wr.spd * 0.5 + rnd(0, 6));
                if (win > 0) wr.slow = 0.45; else cb.stum = 0.35;
            }
        });
        S.ball.h = (S.qb.handT > 0 && S.off.P.qb) ? O.QB : O.QB;
        if (!S.user) selectUser(Dn.MLB);
        if (S.audible) uiBanner(S.audible, "", 1.1);
        D.snaps = (D.snaps || 0) + 1;
        if (D.snaps <= 3) {                                      // a reminder of the controls on your first few snaps
            var touch = W.matchMedia && W.matchMedia("(pointer: coarse)").matches;
            uiHint(touch ? "HOLD AND DRAG TO RUN · <em>DOUBLE-TAP</em> TO DIVE · TAP A TEAMMATE TO SWITCH"
                         : "<em>WASD</em> MOVE · <em>SPACE</em> DIVE · <em>E</em> SWITCH TO THE MAN NEAREST THE BALL");
            clearTimeout(D.hintT); D.hintT = setTimeout(function () { if (S) uiHint(""); }, 3200);
        } else uiHint("");
    }

    function assignDefense() {
        var Dn = S.Dn, O = S.O, by = S.by, k = S.call.play, adj = S.call.adj;
        var z = function (depth, y, deep) { return { t: "zone", dx: depth, y: y, deep: !!deep }; };
        var m = function (who) { return { t: "man", who: O[who] }; };
        var rush = { t: "rush" };
        S.DL.forEach(function (p) { p.a = { t: "rush", edge: /DE/.test(p.role) }; });
        var slotS = O.WR3.y < by ? -1 : 1;
        switch (k) {
            case "c2":
                Dn.CB1.a = z(5, TOP + 42); Dn.CB2.a = z(5, BOT - 42); Dn.FS.a = z(15, CY - 88, 1); Dn.SS.a = z(15, CY + 88, 1);
                Dn.WLB.a = z(8, by - 62); Dn.MLB.a = z(11, by); Dn.SLB.a = z(8, by + 62); break;
            case "c4":
                Dn.CB1.a = z(13, CY - 128, 1); Dn.FS.a = z(14, CY - 46, 1); Dn.SS.a = z(14, CY + 46, 1); Dn.CB2.a = z(13, CY + 128, 1);
                Dn.WLB.a = z(6, by - 92); Dn.MLB.a = z(7, by); Dn.SLB.a = z(6, by + 92); break;
            case "c1":
                Dn.CB1.a = m("WR1"); Dn.CB2.a = m("WR2"); Dn.SS.a = m("WR3"); Dn.SLB.a = m("TE"); Dn.WLB.a = m("RB");
                Dn.MLB.a = z(9, by); Dn.FS.a = z(17, CY, 1); break;
            case "c0":
                Dn.CB1.a = m("WR1"); Dn.CB2.a = m("WR2"); Dn.FS.a = m("WR3"); Dn.SS.a = m("TE"); Dn.MLB.a = m("RB");
                Dn.WLB.a = { t: "rush", blitz: 1 }; Dn.SLB.a = { t: "rush", blitz: 1 }; break;
            case "fz":
                Dn.DE2.a = z(4, BOT - 50); Dn.WLB.a = { t: "rush", blitz: 1 }; Dn.SS.a = { t: "rush", blitz: 1 };
                Dn.CB1.a = z(15, CY - 118, 1); Dn.CB2.a = z(15, CY + 118, 1); Dn.FS.a = z(16, CY, 1);
                Dn.MLB.a = z(7, by); Dn.SLB.a = z(6, by - 90); break;
            case "nb":
                Dn.SS.a = { t: "rush", blitz: 1 }; Dn.CB1.a = m("WR1"); Dn.CB2.a = m("WR2");
                Dn.SLB.a = m("WR3"); Dn.WLB.a = m("TE"); Dn.MLB.a = m("RB"); Dn.FS.a = z(17, CY, 1); break;
            case "rs":
                Dn.CB1.a = m("WR1"); Dn.CB2.a = m("WR2"); Dn.FS.a = m("WR3"); Dn.SS.a = m("TE");
                Dn.WLB.a = { t: "fill" }; Dn.MLB.a = { t: "fill" }; Dn.SLB.a = { t: "fill" }; break;
            default:   // c3
                Dn.CB1.a = z(15, CY - 118, 1); Dn.CB2.a = z(15, CY + 118, 1); Dn.FS.a = z(16, CY, 1);
                Dn.SS.a = z(6, by + slotS * 96); Dn.WLB.a = z(7, by - 48); Dn.MLB.a = z(8, by); Dn.SLB.a = z(7, by + 48);
                if (slotS < 0) Dn.WLB.a = z(6, by - 96), Dn.SS.a = z(7, by + 48), Dn.SLB.a = z(7, by + 92);
        }
        if (adj.spy) {
            var spy = Dn.MLB.a && Dn.MLB.a.t === "rush" ? Dn.WLB : Dn.MLB;
            spy.a = { t: "spy" };
        }
        S.DL.forEach(function (p) { if (p.a.t === "rush") { p.a.contain = adj.rush === "contain" && /DE/.test(p.role); p.a.crash = adj.rush === "crash"; } });
        // play action: the run defenders take a false step
        if (S.off.P.pa) S.all.forEach(function (p) { if (p.side === "D" && /LB|SS/.test(p.role)) p.bite = 0.45 * (1 - p.skl / 13); });
        S.all.forEach(function (p) { if (p.side === "D" && p.a && p.a.t === "zone") p.a.ty = p.a.y; });
    }

    /* ======================================================================
       Simulation
       ====================================================================== */
    function carrier() { return S.ball.st === "held" ? S.ball.h : null; }
    function opp(p) { return p.side === "O" ? "D" : "O"; }
    function free(p) { return p.down <= 0 && p.stum <= 0 && !p.eng; }
    function goalX(side) { return side === "O" ? spotX(50) : spotX(-50); }   // where a carrier of that side scores

    function want(p, tx, ty, sp) {                     // run toward a point at a fraction of top speed
        var dx = tx - p.x, dy = ty - p.y, l = hyp(dx, dy);
        if (l < 2) { p.dvx = p.dvy = 0; return l; }
        var v = p.vmax * (sp === undefined ? 1 : sp);
        if (l < 10) v *= l / 10;
        p.dvx = dx / l * v; p.dvy = dy / l * v;
        return l;
    }
    function pursue(p, t, sp) {                        // head for where the target will be
        var tt = dist(p, t) / Math.max(60, p.vmax);
        tt = Math.min(tt, 0.8);
        return want(p, t.x + t.vx * tt, t.y + t.vy * tt, sp);
    }

    function step(dt) {
        S.t += dt;
        if (S.msgT > 0) S.msgT -= dt;
        switch (S.phase) {
            case "presnap0": if (S.t > 0.5) { S.phase = "call"; S.t = 0; uiCall(); } break;
            case "call": if (D.auto) { S.call.play = D.forceCall || DPLAYS[(Math.random() * 8) | 0].k; S.call.dis = D.forceDis || DISG[(Math.random() * 4) | 0][0]; callDone(); } break;
            case "presnap":
                if (D.auto && !S.user) { var ds = ["MLB", "WLB", "SLB", "FS", "SS", "CB1", "DE1"]; selectUser(S.Dn[ds[(Math.random() * ds.length) | 0]]); }
                if (S.user && S.pickT >= 0 && S.t - S.pickT > 0.75) snap();
                else if (S.t > 12 && !S.user) { selectUser(S.Dn.MLB); S.pickT = S.t; }
                break;
            case "live": live(dt); break;
            case "dead":
                if (S.t > 1.7) afterPlay();
                break;
        }
        if (!S) return;                                          // the drive just ended
        moveAll(dt);
        camFollow(false);
    }

    function live(dt) {
        S.clockAcc += dt;
        while (S.clockAcc >= 0.7) { S.clockAcc -= 0.7; tick(1); }
        var b = S.ball, O = S.O, P = S.off.P;
        // ---- ball
        if (b.st === "held") { b.x = b.h.x; b.y = b.h.y; }
        else if (b.st === "air") {
            b.t += dt;
            var f = clamp(b.t / b.T, 0, 1);
            b.x = b.sx + (b.tx - b.sx) * f; b.y = b.sy + (b.ty - b.sy) * f; b.z = 4 * b.peak * f * (1 - f) + 10 * (1 - f);
            if (f >= 1) arrive();
        } else if (b.st === "loose") {
            b.t += dt; b.x += b.vx * dt; b.y += b.vy * dt; b.vx *= 0.96; b.vy *= 0.96; b.z = Math.max(0, 14 * Math.sin(Math.min(Math.PI, b.t * 6)) * (1 - b.t));
            looseBall();
        }
        if (S.phase !== "live") return;
        var car = carrier();
        // ---- offense
        qbThink(dt);
        S.all.forEach(function (p) {
            if (p === S.user && !D.auto) return;
            if (p.down > 0 || p.stum > 0) { p.dvx = p.dvy = 0; return; }
            if (p === car && p !== O.QB) { runner(p, dt); return; }
            if (p === car && p === O.QB && S.qb.mode === "run") { runner(p, dt); return; }
            if (p === O.QB && p === car) return;                // the QB with the ball is run by qbThink
            if (p.side === "O") offJob(p, dt, car); else defJob(p, dt, car);
        });
        userControl(dt);
        blocks(dt);
        tackles(dt);
        checkDead();
    }

    /* ---- the quarterback ---- */
    function qbThink(dt) {
        var q = S.qb, QB = S.O.QB, P = S.off.P, b = S.ball;
        if (b.h !== QB || b.st !== "held") return;
        if (QB.down > 0) return;
        var t = S.t, d = S.d;
        // runs: hand it off (or keep it on a sneak)
        if (P.type === "run") {
            if (P.qb) { q.mode = "run"; S.runSeen = true; return; }
            var rb = S.O.RB;
            if (t >= q.handT && dist(QB, rb) < 24) { b.h = rb; q.mode = "handed"; S.runSeen = true; rb.a = { t: "carry", gapT: 0.4 }; return; }
            want(QB, rb.x, rb.y, 0.45); return;
        }
        // play action fake
        if (P.pa && !q.faked) { if (t < 0.45) { want(QB, QB.x - d * 4, QB.y + S.strong * 8, 0.35); return; } q.faked = true; }
        // drop back
        if (q.mode === "drop") {
            var dropTo = fx(-(P.drop === 3 ? 3 : (P.drop === 5 ? 6 : 8.5)) - (S.form === "single" || S.form === "heavy" ? 0 : 1));
            want(QB, dropTo, S.by, 0.55);
            if (t >= q.dropT) { q.mode = "read"; q.readT = t; }
            return;
        }
        var pres = pressure();
        if (q.mode === "read") {
            // hold the pocket, slide away from the rush
            var rusher = pres.who;
            if (rusher && pres.d < 55) want(QB, QB.x - d * 4, QB.y + (QB.y > rusher.y ? 16 : -16), 0.4); else { QB.dvx = QB.dvy = 0; }
            var tr = t - q.readT;
            // screens: get it out quick
            if (P.screen && tr > 0.35) { throwTo(S.O.RB, 0); return; }
            // fooled by the disguise: he trusts his pre-snap read on the first look
            if (S.fooled && q.readI === 0 && tr > 0.12 && tr < q.recog && chance(dt * 4 * (0.75 - QB.skl * 0.045))) {
                if (validRecv(S.O[q.prog[0]])) { throwTo(S.O[q.prog[0]], 0); return; }
            }
            var thr = 24 - pres.p * 14 - Math.min(18, tr * 7);
            var cand = S.O[q.prog[q.readI]];
            if (cand) {
                var o = openness(cand);
                if (o > thr && validRecv(cand)) { throwTo(cand, o); return; }
                if (tr > (q.readI + 1) * (0.44 - QB.skl * 0.015)) q.readI++;
            } else {
                // out of reads: best option, scramble, or throw it away
                var best = null, bo = -999;
                q.prog.forEach(function (r) { var p = S.O[r]; if (!validRecv(p)) return; var oo = openness(p); if (oo > bo) { bo = oo; best = p; } });
                if (best && bo > 18 - tr * 4) { throwTo(best, bo); return; }
                if (pres.p > 0.55 || tr > 2.4) {
                    if (QB.spd >= 6 || chance(dt * 1.5)) { q.mode = "scramble"; q.scrT = t; return; }
                    if (tr > 2.2) { throwAway(); return; }
                }
            }
            if (pres.p > 0.8 && tr > 0.3) {
                if (QB.spd >= 6 && chance(dt * (1.5 + QB.spd * 0.3))) { q.mode = "scramble"; q.scrT = t; return; }
                var bb = null, bo3 = -999;
                q.prog.forEach(function (r) { var p = S.O[r]; if (!validRecv(p)) return; var oo = openness(p); if (oo > bo3) { bo3 = oo; bb = p; } });
                if (bb && bo3 > -12 && chance(dt * (2 + QB.skl * 0.3))) { throwTo(bb, bo3); return; }
                if (chance(dt * (0.8 + QB.skl * 0.15)) && (QB.skl >= 6 || chance(0.5))) { throwAway(); return; }
            }
            return;
        }
        if (q.mode === "scramble") {
            // run to open grass; look downfield while he's still behind the line
            var dir = openLane(QB, true);
            QB.dvx = dir.x * QB.vmax; QB.dvy = dir.y * QB.vmax;
            if (depthOf(QB) > 0.3) { q.mode = "run"; S.past = true; return; }
            if (t - q.scrT > 0.35) {
                var best2 = null, bo2 = -999;
                q.prog.forEach(function (r) { var p = S.O[r]; if (!validRecv(p)) return; var oo = openness(p); if (oo > bo2) { bo2 = oo; best2 = p; } });
                if (best2 && bo2 > 30) { throwTo(best2, bo2, true); return; }
                if (t - q.scrT > 1.6 && (QB.y < TOP + 40 || QB.y > BOT - 40)) { throwAway(); return; }
            }
        }
    }
    function validRecv(p) { return p && p.a && (ROUTES[p.a.t] || p.a.t === "screen") && p.down <= 0; }
    function pressure() {
        var QB = S.O.QB, best = 999, who = null;
        S.all.forEach(function (p) { if (p.side !== "D" || p.down > 0 || p.eng) return; var dd = dist(p, QB); if (dd < best) { best = dd; who = p; } });
        return { d: best, who: who, p: clamp((80 - best) / 55, 0, 1) };
    }
    /* how open a receiver will be when the ball gets there (units; > 0 means open) */
    function openness(r) {
        var QB = S.O.QB;
        var vb = 400 + QB.skl * 10, tt = 0.15;
        var rx = r.x, ry = r.y;
        for (var i = 0; i < 2; i++) { var dd = hyp(rx - QB.x, ry - QB.y); tt = dd / vb + 0.12; rx = r.x + r.vx * tt; ry = r.y + r.vy * tt; }
        rx = clamp(rx, Math.min(spotX(-55), spotX(55)), Math.max(spotX(-55), spotX(55))); ry = clamp(ry, TOP + 4, BOT - 4);
        var o = 999, lane = 0;
        S.all.forEach(function (p) {
            if (p.side !== "D" || p.down > 0 || p.eng) return;
            var sep = hyp(p.x - rx, p.y - ry) - p.vmax * Math.max(0, tt - 0.3) * 0.85 - 8;
            if (sep < o) o = sep;
            // defenders sitting in the throwing lane
            var sx = rx - QB.x, sy = ry - QB.y, L2 = sx * sx + sy * sy;
            if (L2 > 1) {
                var f = ((p.x - QB.x) * sx + (p.y - QB.y) * sy) / L2;
                if (f > 0.3 && f < 0.95) {
                    var px = QB.x + sx * f, py = QB.y + sy * f, ld = hyp(p.x - px, p.y - py);
                    if (ld < 16 + f * 12) lane = Math.max(lane, 28 - ld);
                }
            }
        });
        if (ry < TOP + 6 || ry > BOT - 6) o -= 30;
        return o - lane;
    }
    function throwTo(r, o, onRun) {
        var QB = S.O.QB, b = S.ball, pres = pressure();
        var vb = 400 + QB.skl * 10, rx = r.x, ry = r.y, tt = 0.2;
        for (var i = 0; i < 3; i++) { tt = hyp(rx - QB.x, ry - QB.y) / vb + 0.05; rx = r.x + r.vx * tt; ry = r.y + r.vy * tt; }
        var dd = hyp(rx - QB.x, ry - QB.y);
        var err = (12 - QB.skl) * 2.6 + pres.p * 14 + (onRun ? 10 : 0) + dd / 30;
        var a = Math.random() * 6.283, m = err * Math.sqrt(Math.random());
        rx += Math.cos(a) * m; ry += Math.sin(a) * m * 0.7;
        b.st = "air"; b.h = null; b.sx = QB.x; b.sy = QB.y; b.tx = rx; b.ty = clamp(ry, TOP - 30, BOT + 30); b.t = 0;
        b.T = Math.max(0.25, dd / vb); b.peak = Math.min(70, 12 + dd * 0.16); b.tgt = r;
        S.thrown = true; S.qb.mode = "thrown";
        QB.anim = "throw"; QB.at = 0;
        r.a = { t: "catch", x: b.tx, y: b.ty };
        say("throw to " + r.role + " open " + Math.round(o));
    }
    function throwAway() {
        var QB = S.O.QB, b = S.ball;
        b.st = "air"; b.h = null; b.sx = QB.x; b.sy = QB.y; b.tx = QB.x + S.d * 260; b.ty = QB.y < CY ? TOP - 60 : BOT + 60; b.t = 0;
        b.T = 0.8; b.peak = 50; b.tgt = null; S.thrown = true; S.qb.mode = "thrown"; QB.anim = "throw"; QB.at = 0; S.away = true;
    }

    /* ---- ball arrives ---- */
    function arrive() {
        var b = S.ball, L = { x: b.tx, y: b.ty };
        if (L.y < TOP - 4 || L.y > BOT + 4 || S.away) return incomplete(S.away ? "THROWN AWAY" : "INCOMPLETE");
        var u = S.user, best = null, bd = 99, rec = null, rd = 99;
        S.all.forEach(function (p) {
            if (p.down > 0 || p.eng) return;
            var dd = hyp(p.x - L.x, p.y - L.y);
            if (p.side === "D" && p !== u && dd < bd) { bd = dd; best = p; }
            if (p.side === "O" && p !== S.O.QB && !/LT|LG|^C$|RG|RT/.test(p.role) && dd < rd) { rd = dd; rec = p; }
        });
        // you get the first shot at it
        if (u && u.down <= 0 && !u.eng) {
            var ud = hyp(u.x - L.x, u.y - L.y);
            var reach = u.dive > 0 ? 26 : 20;
            if (ud < reach) {
                var pInt = clamp(0.3 + u.skl * 0.045 - ud * 0.011 + (u.dive > 0 ? 0.1 : 0) - (rec && rd < ud ? 0.15 : 0), 0.12, 0.85);
                if (chance(pInt)) return intercept(u);
                if (chance(0.75)) return incomplete("BROKEN UP!", u);
            }
        }
        var contest = 0;
        S.all.forEach(function (p) { if (p.side === "D" && p !== u && p.down <= 0 && !p.eng && hyp(p.x - L.x, p.y - L.y) < 18) contest++; });
        if (best && bd < 15) {
            var pi = clamp(0.05 + best.skl * 0.015 + (rec && bd < rd ? 0.15 : 0) + (S.fooled ? 0.06 : 0), 0, 0.4);
            if (chance(pi)) return intercept(best);
        }
        if (rec && rd < 17) {
            var pc = clamp(0.88 - contest * 0.3 + (rec.skl - 5) * 0.03 - (rd / 17) * 0.3, 0.1, 0.94);
            if (chance(pc)) {
                b.st = "held"; b.h = rec; S.caught = true; rec.a = { t: "carry" }; rec.anim = "catch"; rec.at = 0;
                if (rec.y < TOP || rec.y > BOT) return incomplete("OUT OF BOUNDS");
                S.past = depthOf(rec) > 0;
                return;
            }
            return incomplete(contest ? "BROKEN UP" : "DROPPED", contest ? best : null);
        }
        incomplete("INCOMPLETE");
    }
    function incomplete(txt, who) {
        var b = S.ball; b.st = "dead"; b.z = 0;
        dead({ kind: "inc", txt: txt, who: who });
    }
    function intercept(p) {
        var b = S.ball; b.st = "held"; b.h = p; S.turn = true; p.a = { t: "carry" };
        p.anim = "catch"; p.at = 0;
        if (p !== S.user) selectUser(p);                 // you run it back
        uiBanner("INTERCEPTED!", p.name.toUpperCase(), 1.4);
        S.all.forEach(function (q) { q.eng = null; });
        say("INT by " + p.role);
    }
    function looseBall() {
        var b = S.ball;
        if (b.t < 0.35) return;
        var best = null, bd = 99;
        S.all.forEach(function (p) { if (p.down > 0) return; var dd = hyp(p.x - b.x, p.y - b.y); if (dd < bd) { bd = dd; best = p; } });
        if (best && bd < 12) {
            b.st = "held"; b.h = best; best.a = { t: "carry" };
            if (best.side === "D") { S.turn = true; selectUser(best); uiBanner("FUMBLE RECOVERED!", best.name.toUpperCase(), 1.4); }
            else uiBanner("FUMBLE...", S.offName.toUpperCase() + " RECOVERS", 1.2);
        }
        if (b.t > 3) { b.st = "held"; b.h = best || S.O.QB; }
    }

    /* ---- offense players without the ball ---- */
    function offJob(p, dt, car) {
        var a = p.a || {}, d = S.d;
        if (p.slow > 0) { p.slow -= dt; want(p, p.x + d * 10, p.y, 0.15); return; }
        if (S.turn) {                                            // they try to tackle the returner
            if (car) pursue(p, car, 0.97); return;
        }
        if (car && car.side === "O" && (S.caught || S.past || S.runSeen) && p !== car) {   // block for the runner
            var tgt = nearestFoe(p, car, 90);
            if (tgt) { want(p, tgt.x - (tgt.x - car.x) * 0.15, tgt.y, 0.95); if (dist(p, tgt) < 13 && !tgt.eng && !p.eng && chance(dt * 1.5)) engage(p, tgt, 1); }
            else want(p, car.x + d * 40, car.y + (p.y > car.y ? 25 : -25), 0.7);
            return;
        }
        if (a.t === "pass" || a.t === "block") { passPro(p, dt); return; }
        if (a.t === "screenblock") { if (S.t < 0.7) passPro(p, dt); else want(p, fx(2), S.O.RB.y + (p.y - S.by) * 0.5, 0.6); return; }
        if (a.t === "runblock") { runBlock(p, dt); return; }
        if (a.t === "stalk") { var cb = nearestFoe(p, p, 120); if (cb) { want(p, cb.x - d * 8, cb.y, 0.8); if (dist(p, cb) < 13 && !cb.eng && !p.eng && cb !== S.user && chance(dt * 2)) engage(p, cb, 1.2); } return; }
        if (a.t === "mesh") { want(p, S.O.QB.x - d * 3, S.O.QB.y + (p.y < S.O.QB.y ? -6 : 6), 1); return; }
        if (a.t === "lead") { want(p, fx(1), S.runGapY, 0.9); return; }
        if (a.t === "fake") { if (S.t < 0.7) want(p, fx(0), S.by + S.strong * 20, 0.8); else passPro(p, dt); return; }
        if (a.t === "catch") { want(p, a.x, a.y, 1); return; }
        if (p.route) {
            var w = p.route[p.ri];
            if (!w) { p.dvx = p.dvy = 0; return; }
            var l = want(p, w.x, w.y, 1);
            if (l < 10) { if (p.ri < p.route.length - 1) p.ri++; else if (p.sit) { p.dvx = p.dvy = 0; p.route = null; } }
            return;
        }
        p.dvx = p.dvy = 0;
    }
    function nearestFoe(p, near, maxd) {
        var best = null, bd = maxd || 999;
        S.all.forEach(function (q) { if (q.side === p.side || q.down > 0 || q.eng) return; var dd = dist(q, near); if (dd < bd) { bd = dd; best = q; } });
        return best;
    }
    function passPro(p, dt) {
        var QB = S.O.QB, d = S.d;
        if (p.eng) return;
        // pick up the most dangerous unblocked rusher on my side
        var best = null, bd = 999;
        S.all.forEach(function (q) {
            if (q.side !== "D" || q.eng || q.down > 0 || !q.a || q.a.t !== "rush") return;
            var taken = false;
            S.all.forEach(function (o) { if (o !== p && o.side === "O" && o.pick === q) taken = true; });
            if (taken) return;
            var dd = Math.abs(q.y - p.y) + Math.abs(q.x - p.x) * 0.5;
            if (dd < bd) { bd = dd; best = q; }
        });
        p.pick = best;
        if (best) {
            var tx = best.x + (QB.x - best.x) * 0.12, ty = best.y + (QB.y - best.y) * 0.12;
            want(p, tx, ty, 0.95);
            if (dist(p, best) < 17 && chance(dt * (best === S.user ? 8 : 16))) engage(p, best, 1);
        } else want(p, fx(-2.5), p.y, 0.4);
    }
    function runBlock(p, dt) {
        if (p.eng) return;
        var best = null, bd = 70;
        S.all.forEach(function (q) { if (q.side !== "D" || q.eng || q.down > 0) return; var ahead = (q.x - p.x) * S.d; if (ahead < -8) return; var dd = dist(p, q); if (dd < bd) { bd = dd; best = q; } });
        if (best) { want(p, best.x, best.y, 0.95); if (dist(p, best) < 16 && chance(dt * 14)) engage(p, best, 1); }
        else want(p, p.x + S.d * 40, p.y, 0.7);
    }

    /* ---- blocks ---- */
    function engage(o, dd, mult) {
        if (dd.shedCd > 0) return;
        o.eng = dd; dd.eng = o; o.engT = 0; dd.engT = 0; o.engM = mult || 1;
    }
    function blocks(dt) {
        S.all.forEach(function (p) {
            if (p.shedCd > 0) p.shedCd -= dt;
            if (p.side !== "O" || !p.eng) return;
            var d = p.eng; p.engT += dt;
            if (d.eng !== p || d.down > 0 || p.down > 0) { p.eng = null; if (d.eng === p) d.eng = null; return; }
            // they lean on each other: the rusher moves slowly toward where he wants to go
            var run = S.off.P.type === "run" || S.past || S.caught;
            var base = /WR|RB/.test(p.role) ? 1.1 : (/TE/.test(p.role) ? 0.5 : (run ? 0.5 : 0.12));
            var shed = clamp(base + (d.str - p.str) * 0.05 + (d === S.user ? 0.14 + (S.swim || 0) : 0) + (S.call.adj.rush === "crash" ? 0.05 : 0), 0.03, 2) * (p.engM || 1);
            if (p.engT > 0.25 && chance(dt * shed)) {
                p.eng = null; d.eng = null; d.shedCd = 0.6; d.stum = 0; p.stum = 0.25;
                return;
            }
            var mx = (p.x + d.x) / 2, my = (p.y + d.y) / 2;
            var push = run ? S.d * 26 : -S.d * 12;                   // run blocks drive them back
            if (d.str > p.str + 2) push = -S.d * 16;
            d.x += (mx + S.d * 7 - d.x) * 0.2 + push * dt * 0.5; d.y += (my - d.y) * 0.1;
            p.x += (mx - S.d * 7 - p.x) * 0.2 + push * dt * 0.5; p.y += (my - p.y) * 0.1;
            d.vx = d.vy = 0; p.vx = p.vy = 0;
        });
    }

    /* ---- defenders (the ones you're not controlling) ---- */
    function defJob(p, dt, car) {
        var a = p.a || {}, d = S.d, QB = S.O.QB, b = S.ball;
        if (p.eng) { if (car) want(p, car.x, car.y, 0.25); else want(p, QB.x, QB.y, 0.25); return; }
        if (S.turn) {                                            // block for our returner
            if (p === car) return;
            var foe = car ? nearestFoe(p, car, 110) : null;
            if (foe) { want(p, foe.x, foe.y, 0.95); if (dist(p, foe) < 12 && !foe.eng && chance(dt * 3)) engage(foe, p, 1.3); }
            else if (car) want(p, car.x - d * 40, car.y + (p.y > car.y ? 30 : -30), 0.8);
            return;
        }
        // the ball is in the air: break on it
        if (b.st === "air" && b.tgt) {
            var ttl = b.T - b.t, react = 0.08 + (10 - p.skl) * 0.03;
            var dl = hyp(p.x - b.tx, p.y - b.ty);
            if (b.t > react && dl < p.vmax * (ttl + 0.25) + 18 && dl < 230) { want(p, b.tx, b.ty, 1); return; }
        }
        if (b.st === "loose") { want(p, b.x, b.y, 1); return; }
        // somebody's running with it past the line (or it's caught): everyone runs to the ball
        var running = car && car.side === "O" && (S.caught || S.past || (S.runSeen && S.t > 0.25 + (10 - p.skl) * 0.03 + (p.bite || 0)) || (car === QB && S.qb.mode === "run"));
        if (running && a.t !== "rush") { tacklePursuit(p, car, dt); return; }
        if (p.bite > 0 && S.t < p.bite) { want(p, p.x - d * 30, p.y, 0.7); return; }
        switch (a.t) {
            case "rush": rushQB(p, dt, car); return;
            case "spy":
                if (S.qb.mode === "scramble" || S.qb.mode === "run") { tacklePursuit(p, QB, dt); return; }
                want(p, fx(6), QB.y, 0.7); return;
            case "fill":
                if (car && car !== QB) { tacklePursuit(p, car, dt); return; }
                if (S.t < 0.5) { want(p, fx(-0.5), p.y + (S.by - p.y) * 0.3, 0.9); return; }
                if (S.off.P.type === "pass") { want(p, fx(7), S.by + (p.y - S.by) * 1.3, 0.85); return; }
                tacklePursuit(p, car || QB, dt); return;
            case "man": manCover(p, a.who, dt); return;
            case "zone": zoneCover(p, a, dt); return;
        }
        if (car) tacklePursuit(p, car, dt);
    }
    function rushQB(p, dt, car) {
        var QB = S.O.QB, a = p.a, d = S.d;
        var target = (car && car !== QB && (S.runSeen || S.caught)) ? car : QB;
        if (target !== QB) { tacklePursuit(p, target, dt); return; }
        var sp = 1;
        if (a.contain) {                                         // stay outside the QB so he can't escape
            var side = p.y < QB.y ? -1 : 1;
            var cy = QB.y + side * 26;
            if (Math.abs(p.x - QB.x) > 34) { want(p, QB.x + d * 10, cy, 0.92); return; }
        }
        if (a.crash) sp = 1.04;
        pursue(p, QB, sp);
    }
    function tacklePursuit(p, car, dt) { pursue(p, car, 1); }
    function manCover(p, r, dt) {
        if (!r) return;
        if (r.a && (r.a.t === "block" || r.a.t === "pass" || r.a.t === "fake") && S.t > 0.6) {
            // my man stayed in to block: help where the ball goes
            if (S.qb.mode === "scramble") { tacklePursuit(p, S.O.QB, dt); return; }
            want(p, fx(4), r.y, 0.6); return;
        }
        // react to where he WAS (reaction time from skill), stay a step inside and underneath
        var lag = clamp(0.32 - p.skl * 0.025, 0.07, 0.3), h = r.hist, i = h.length - 1, past = h[0] || r;
        while (i > 0 && h[i].t > S.t - lag) i--;
        if (h[i]) past = h[i];
        var tx = past.x + (r.x - past.x) * 0.4 - S.d * 7 + r.vx * 0.12, ty = past.y + (S.by - past.y) * 0.06 + r.vy * 0.12;
        want(p, tx, ty, 1);
    }
    function zoneCover(p, a, dt) {
        var QB = S.O.QB, lx = fx(a.dx), ly = a.y;
        if (S.t < 0.35) { want(p, lx, ly, 0.9); return; }
        // look for the most dangerous receiver in my area
        var R = a.deep ? 120 : 78, best = null, bs = -1e9;
        ["WR1", "WR2", "WR3", "TE", "RB"].forEach(function (k) {
            var r = S.O[k]; if (!validRecv(r)) return;
            var dd = hyp(r.x - lx, (r.y - ly) * 1.2);
            if (dd > R + 30) return;
            var sc = -dd + depthOf(r) * (a.deep ? 9 : 2);
            if (sc > bs) { bs = sc; best = r; }
        });
        if (!best) { want(p, lx, ly + (QB.y - ly) * 0.1, 0.8); return; }
        if (a.deep) {                                            // stay deeper than anyone in my area
            var dep = Math.max(a.dx, depthOf(best) + 4);
            want(p, fx(dep), ly + (best.y - ly) * 0.65, 1);
        } else {                                                 // sit between him and the QB
            var tx = best.x - S.d * 10, ty = best.y + (QB.y - best.y) * 0.12;
            var ox = tx - lx, oy = ty - ly, ol = hyp(ox, oy);
            if (ol > R) { tx = lx + ox / ol * R; ty = ly + oy / ol * R; }
            want(p, tx, ty, 0.95);
        }
    }

    /* ---- ball carrier AI (CPU) ---- */
    function openLane(p, scramble) {
        var gx = p.side === "O" ? S.d : -S.d;
        var bestA = 0, bestS = -1e9;
        for (var k = -6; k <= 6; k++) {
            var ang = k * (scramble ? 0.24 : 0.2), cx = Math.cos(ang) * gx, cy = Math.sin(ang);
            var px = p.x + cx * 60, py = p.y + cy * 60;
            var sc = cx * gx * 60;
            var danger = 0;
            S.all.forEach(function (q) {
                if (q.side === p.side || q.down > 0 || q.eng) return;
                var dd = hyp(q.x - px, q.y - py);
                if (dd < 75) danger += (75 - dd) * (75 - dd) / 75;
            });
            sc -= danger * 1.15;
            if (py < TOP + 14 || py > BOT - 14) sc -= 140;
            if (scramble) sc += Math.abs(cy) * 18;
            if (sc > bestS) { bestS = sc; bestA = ang; }
        }
        var lx = Math.cos(bestA) * gx, ly = Math.sin(bestA);
        return { x: lx, y: ly };
    }
    function runner(p, dt) {
        var a = p.a || {};
        if (a.gapT > 0) { a.gapT -= dt; want(p, fx(1.5), S.runGapY, 1); if (depthOf(p) > -0.2) a.gapT = 0; return; }
        var dir = openLane(p, false);
        var sp = 1;
        // jukes: a defender is right in front of him and closing
        if (p.jukeCd > 0) p.jukeCd -= dt;
        if (p.jukeT > 0) { p.jukeT -= dt; p.dvx = p.jvx; p.dvy = p.jvy; return; }
        var th = null, td = 34;
        S.all.forEach(function (q) {
            if (q.side === p.side || q.down > 0 || q.eng || q.stum > 0) return;
            var dd = dist(p, q), ahead = (q.x - p.x) * (p.side === "O" ? S.d : -S.d);
            if (dd < td && ahead > -4) { td = dd; th = q; }
        });
        var tryJuke = false;
        if (th && td > 14 && p.jukeCd <= 0 && p.lastTh !== th) { p.lastTh = th; tryJuke = chance(0.1 + p.skl * 0.03 + p.spd * 0.01); }
        if (tryJuke) {
            var side = (th.y > p.y) ? -1 : 1;
            if (p.y + side * 40 < TOP + 10 || p.y + side * 40 > BOT - 10) side = -side;
            p.jvx = dir.x * p.vmax * 0.5; p.jvy = side * p.vmax * 1.05;
            p.jukeT = 0.22; p.jukeCd = 1.6; p.juking = th; D.debug.jukes = (D.debug.jukes || 0) + 1;
            if (th !== S.user && chance(0.12 + (p.skl - th.skl) * 0.04)) th.stum = 0.3;   // froze him
            return;
        }
        // QBs slide instead of taking a big hit
        if (p === S.O.QB && th && td < 24 && depthOf(p) > 2 && p.str < 7 && chance(0.6)) { p.slideT = 0.01; dead({ kind: "slide", who: p }); return; }
        p.dvx = dir.x * p.vmax * sp; p.dvy = dir.y * p.vmax * sp;
    }

    /* ---- you ---- */
    var K = {}, PTR = { down: false, sx: 0, sy: 0, t0: 0, moved: false, lastTap: 0, id: null };
    function selectUser(p) {
        if (!p || p.side !== (S.turn ? p.side : "D")) return;
        S.user = p;
        if (S.phase === "presnap" && S.pickT < 0) { S.pickT = S.t; uiHint(""); }
    }
    function userControl(dt) {
        var u = S.user;
        if (!u || D.auto) return;
        S.swim = 0;
        if (u.down > 0) { u.dvx = u.dvy = 0; return; }
        if (u.dive > 0) return;
        var ix = (K.d || K.arrowright ? 1 : 0) - (K.a || K.arrowleft ? 1 : 0), iy = (K.s || K.arrowdown ? 1 : 0) - (K.w || K.arrowup ? 1 : 0);
        var vx = 0, vy = 0;
        if (ix || iy) { var l = hyp(ix, iy); vx = ix / l; vy = iy / l; }
        else if (PTR.down && PTR.moveOk) {
            var w = toWorld(PTR.sx, PTR.sy), dx = w.x - u.x, dy = w.y - u.y, dl = hyp(dx, dy);
            if (dl > 5) { vx = dx / dl * Math.min(1, dl / 16); vy = dy / dl * Math.min(1, dl / 16); }
        }
        var sp = u.vmax * 1.04 * (u === carrier() ? 0.97 : 1);
        u.dvx = vx * sp; u.dvy = vy * sp;
        if (u.eng && Math.abs(vy) > 0.5) S.swim = 0.3;         // working across the blocker helps shed him
        if (u.eng) { u.dvx *= 0.25; u.dvy *= 0.25; }
    }
    function userDive() {
        var u = S && S.user;
        if (!u || S.phase !== "live" || u.down > 0 || u.dive > 0 || u.eng) return;
        var vx = u.vx, vy = u.vy, l = hyp(vx, vy);
        if (l < 20) { vx = u.face; vy = 0; l = 1; }
        u.dive = 0.32; u.vx = vx / l * u.vmax * 1.3; u.vy = vy / l * u.vmax * 1.3; u.dvx = u.vx; u.dvy = u.vy; u.anim = "dive"; u.at = 0;
    }
    function userSwitch() {
        if (!S || S.phase !== "live" || S.turn) return;
        var b = S.ball, best = null, bd = 1e9, tx = b.st === "air" ? b.tx : b.x, ty = b.st === "air" ? b.ty : b.y;
        S.all.forEach(function (p) { if (p.side !== "D" || p === S.user || p.down > 0) return; var dd = hyp(p.x - tx, p.y - ty); if (dd < bd) { bd = dd; best = p; } });
        if (best) S.user = best;
    }

    /* ---- tackles ---- */
    function tackles(dt) {
        var car = carrier();
        if (!car || car.down > 0) return;
        var foes = car.side === "O" ? "D" : "O";
        var hits = 0, made = false, by = null;
        S.all.forEach(function (q) {
            if (q.side !== foes || q.down > 0 || q.stum > 0 || q.eng) return;
            if (q.tackCd > 0) { q.tackCd -= dt; return; }
            var reach = q.dive > 0 ? 20 : 13;
            if (dist(q, car) > reach) return;
            hits++;
            q.tackCd = 0.32;
            var p = 0.74 + ((q.str + q.skl) - (car.str + car.spd * 0.5)) * 0.03 + (q.dive > 0 ? 0.18 : 0) + (q === S.user ? 0.08 : 0) + (hits - 1) * 0.15 - (car.jukeT > 0 || car.juking === q ? 0.18 : 0);
            if (car === S.O.QB && S.qb.mode !== "run" && depthOf(car) < 0) p += 0.15;   // QBs in the pocket go down
            D.debug.tAtt = (D.debug.tAtt || 0) + 1;
            if (chance(clamp(p, 0.15, 0.95))) { made = true; by = q; }
            else { D.debug.tMiss = (D.debug.tMiss || 0) + 1; q.stum = 0.32; car.slow = 0; car.vx *= 0.6; car.vy *= 0.6; if (q === S.user) uiBanner("MISSED TACKLE", "", 0.6); }
        });
        if (made) {
            var sack = car === S.O.QB && !S.thrown && depthOf(car) < 0 && S.qb.mode !== "run";
            // fumbles
            var fp = (sack ? 0.07 : 0.018) + (by.str - car.str) * 0.004 + (by.dive > 0 ? 0.01 : 0);
            if (!S.turn && chance(clamp(fp, 0.005, 0.12))) {
                var b = S.ball; b.st = "loose"; b.h = null; b.t = 0; b.x = car.x; b.y = car.y; b.vx = rnd(-90, 90); b.vy = rnd(-70, 70);
                car.down = 1.1; car.anim = "fall"; car.at = 0;
                uiBanner("FUMBLE!", "", 1);
                return;
            }
            car.down = 1.2; car.anim = "fall"; car.at = 0;
            car.x += car.vx * 0.06; car.y += car.vy * 0.04;    // falls forward a little
            dead({ kind: sack ? "sack" : "tackle", who: by });
        }
    }

    /* ---- end of a play ---- */
    function checkDead() {
        if (S.phase !== "live") return;
        var car = carrier();
        if (!car) { if (S.t > 9) incomplete("INCOMPLETE"); return; }
        if (car.y < TOP - 2 || car.y > BOT + 2) return dead({ kind: "oob" });
        var sp = (car.x - MID) / (S.d * YD);
        if (car.side === "O") {
            if (sp >= 50) return dead({ kind: "td" });
            if (sp <= -50 && car.down > 0) return dead({ kind: "safety" });
        } else {
            if (sp <= -50) return dead({ kind: "pick6" });
        }
        if (S.t > 14) dead({ kind: "tackle" });
    }
    function dead(r) {
        if (S.phase !== "live") return;
        var car = carrier(), b = S.ball;
        S.phase = "dead"; S.t = 0;
        S.res = r;
        var endX = car ? car.x : null;
        r.endSpot = car ? clamp((endX - MID) / (S.d * YD), -60, 60) : S.spot;
        r.car = car;
        if (b.st === "held") b.st = "dead";
        S.all.forEach(function (p) { p.eng = null; p.dvx = p.dvy = 0; });
        if (car && r.kind !== "td" && r.kind !== "pick6") car.down = Math.max(car.down, 0.9);
        // what happened, in words
        var gain = Math.round(r.endSpot - S.spot), T = "", sub = "";
        if (S.turn) {
            if (r.kind === "pick6") { T = "PICK SIX!"; sub = (car ? car.name.toUpperCase() : "") + " TAKES IT TO THE HOUSE"; }
            else { T = "TURNOVER!"; sub = "YOUR BALL"; }
        } else switch (r.kind) {
            case "inc": T = r.txt || "INCOMPLETE"; sub = r.who && r.who === S.user ? r.who.name.toUpperCase() : ""; break;
            case "td": T = "TOUCHDOWN"; sub = S.offName.toUpperCase(); break;
            case "safety": T = "SAFETY!"; sub = "TWO POINTS"; break;
            case "sack": T = "SACK!"; sub = (r.who ? r.who.name.toUpperCase() + " · " : "") + "LOSS OF " + Math.abs(gain); break;
            case "slide": T = "QB SLIDES"; sub = gain >= 0 ? "GAIN OF " + gain : "LOSS OF " + (-gain); break;
            case "oob": T = "OUT OF BOUNDS"; sub = gain >= 0 ? "GAIN OF " + gain : "LOSS OF " + (-gain); break;
            default: T = gain > 0 ? "GAIN OF " + gain : (gain === 0 ? "NO GAIN" : "LOSS OF " + (-gain)); sub = r.who ? "TACKLE: " + r.who.name.toUpperCase() : "";
        }
        if (r.kind === "td" || r.kind === "pick6") { if (car) { car.anim = "celebrate"; car.at = 0; } }
        uiBanner(T, sub, 1.6);
        say("play: " + S.off.k + " vs " + S.call.play + "/" + S.call.dis + " " + r.kind + " gain " + gain + (S.fooled ? " (fooled)" : ""));
        var st = D.stats, isPass = S.off.P.type === "pass" || S.thrown;
        st.plays++;
        if (S.turn) { st.to++; if (S.thrown) st.int++; }
        else if (r.kind === "sack") { st.sack++; st.pass++; st.passYds += gain; }
        else if (isPass && !S.qb.carrier) { st.pass++; if (r.kind !== "inc") { st.comp++; st.passYds += gain; } if (S.qb.mode === "run" || S.qb.mode === "scramble") st.scr++; }
        else { st.run++; st.runYds += gain; }
        if (r.kind === "td") st.td++;
        st.yds.push(gain);
    }
    function afterPlay() {
        var r = S.res, c = S.c, gain = 0;
        // clock between plays
        var inb = r.kind === "tackle" || r.kind === "sack" || r.kind === "slide";
        if (inb && !S.turn) tick(S.off.hurry ? 2 : (S.off.milk ? 9 : 5));
        var qOver = (+c._yt1 || 0) <= 0 && (+c._zt1 || 0) <= 0;
        if (S.turn) {
            if (r.kind === "pick6") return endDrive("pick6");
            var sp = r.endSpot;
            if (sp >= 50) sp = 30;                               // downed in his own end zone: touchback
            S.spot = sp;
            return endDrive("turnover", { msg: "" });
        }
        if (r.kind === "td") return endDrive("td");
        if (r.kind === "safety") return endDrive("safety");
        if (r.kind !== "inc") { gain = r.endSpot - S.spot; S.spot = clamp(r.endSpot, -49.5, 49.5); }
        S.by = clamp(r.car && r.kind !== "inc" ? r.car.y : S.by, 268, 334);
        S.togo -= gain;
        if (S.togo <= 0) { S.down = 1; S.togo = Math.min(10, 50 - S.spot); if (r.kind !== "inc") uiBanner("FIRST DOWN", S.offName.toUpperCase(), 1.1); }
        else S.down++;
        S.togo = Math.max(1, Math.round(S.togo));
        S.spot = Math.round(S.spot * 2) / 2;
        if (S.down > 4) return endDrive("downs");
        if (qOver) return endDrive("quarter", { down: S.down, togo: S.togo });
        if (S.down === 4) {
            var dec = fourthDown();
            if (dec === "fg") return endDrive("fg");
            if (dec === "punt") return endDrive("punt");
            uiBanner("4TH DOWN", S.offName.toUpperCase() + " IS GOING FOR IT", 1.4);
        }
        setupPlay();
    }

    /* clock: the game's own countdown, one second at a time */
    function tick(n) {
        var c = S.c;
        for (var i = 0; i < n; i++) {
            if ((+c._yt1 || 0) <= 0 && (+c._zt1 || 0) <= 0) break;
            c._EF1 = (+c._EF1 || 0) + 1;
            D.ticking = true;
            try { oxG1(c, c); } finally { D.ticking = false; }
        }
    }

    /* ---- movement ---- */
    function moveAll(dt) {
        var car = carrier();
        S.all.forEach(function (p) {
            if (p.down > 0) { p.down -= dt; p.vx *= 0.85; p.vy *= 0.85; p.x += p.vx * dt; p.y += p.vy * dt; p.at += dt; return; }
            if (p.stum > 0) { p.stum -= dt; p.vx *= 0.9; p.vy *= 0.9; p.x += p.vx * dt; p.y += p.vy * dt; p.at += dt; return; }
            if (p.dive > 0) {
                p.dive -= dt; p.x += p.vx * dt; p.y += p.vy * dt; p.at += dt;
                if (p.dive <= 0) { p.down = 0.55; p.anim = "fall"; p.at = 0.3; }
                return;
            }
            if (p.eng) { p.at += dt * 0.5; return; }
            var acc = (p === car ? 1300 : 1100) * dt;
            var ddx = p.dvx - p.vx, ddy = p.dvy - p.vy, dl = hyp(ddx, ddy);
            if (dl > acc) { ddx = ddx / dl * acc; ddy = ddy / dl * acc; }
            p.vx += ddx; p.vy += ddy;
            var sp = hyp(p.vx, p.vy), cap = p.vmax * (p === S.user ? 1.04 : 1) * (p.jukeT > 0 ? 1.1 : 1);
            if (sp > cap) { p.vx *= cap / sp; p.vy *= cap / sp; sp = cap; }
            p.x += p.vx * dt; p.y += p.vy * dt;
            p.at += dt * (0.4 + sp / 90);
            if (Math.abs(p.vx) > 18) p.face = p.vx > 0 ? 1 : -1;
            if (S.phase === "live") { p.hist.push({ t: S.t, x: p.x, y: p.y }); if (p.hist.length > 40) p.hist.shift(); }
        });
        // don't let players stand inside each other
        var A = S.all;
        for (var i = 0; i < A.length; i++) for (var j = i + 1; j < A.length; j++) {
            var p = A[i], q = A[j];
            if (p.eng === q || p.down > 0 || q.down > 0) continue;
            if (p === car || q === car) continue;
            var dx = q.x - p.x, dy = q.y - p.y, d2 = dx * dx + dy * dy;
            if (d2 < 81 && d2 > 0.01) { var l = Math.sqrt(d2), o = (9 - l) * 0.5; dx /= l; dy /= l; p.x -= dx * o; p.y -= dy * o; q.x += dx * o; q.y += dy * o; }
        }
        // in the air, the ball's shadow follows; on the ground, it sits with its holder
        var b = S.ball;
        if (b.st === "held" && b.h) { b.x = b.h.x; b.y = b.h.y; }
    }

    /* ======================================================================
       Camera and drawing
       ====================================================================== */
    function camFollow(snapNow) {
        var cm = cam(), b = S.ball;
        var fxp = b ? b.x : losX(), fyp = b ? b.y : S.by;
        if (S.phase === "call" || S.phase === "presnap" || S.phase === "presnap0") { fxp = losX() - S.d * 40; fyp = S.by; }
        if (b && b.st === "air") { fxp = b.x; fyp = b.y; }
        var w = S.vw, h = S.vh;
        oF52(cm, w, h);
        var tx = clamp(fxp - w / 2, 0, ROOMW - w), ty = clamp(fyp - h / 2 - 50, 0, 540 - h);
        if (snapNow) { S.camX = tx; S.camY = ty; }
        else { S.camX += (tx - S.camX) * 0.1; S.camY += (ty - S.camY) * 0.1; }
        oW52(cm, S.camX, S.camY);
    }
    function toWorld(cx, cy) {
        var cv = document.getElementById("canvas"), r = cv.getBoundingClientRect(), cm = cam();
        return { x: _T52(cm) + (cx - r.left) / r.width * _I52(cm), y: _V52(cm) + (cy - r.top) / r.height * _K52(cm) };
    }

    var CS = {};
    function cspr(key, w, h, paint) {
        if (CS[key] !== undefined) return CS[key];
        try {
            var cv = document.createElement("canvas"); cv.width = w; cv.height = h;
            paint(cv.getContext("2d"), w, h);
            return (CS[key] = rbSpriteFromCanvas(cv, "rbd_" + key));
        } catch (x) { return (CS[key] = -1); }
    }
    function ring(col) {
        return cspr("ring" + col, 30, 14, function (c) {
            c.strokeStyle = col; c.lineWidth = 2.2; c.fillStyle = col.replace("rgb(", "rgba(").replace(")", ",0.22)");
            c.beginPath(); c.ellipse(15, 7, 13, 5.2, 0, 0, 6.2832); c.fill(); c.stroke();
        });
    }
    function drawLine(c, x, col, alpha) {
        var px = cspr("px", 1, 1, function (g) { g.fillStyle = "#fff"; g.fillRect(0, 0, 1, 1); });
        if (px < 0) return;
        _9s(c, px, 0, x, (TOP + BOT) / 2 - 4, 3, BOT - TOP + 6, 0, bgr(col), alpha);
    }
    function sprFor(p) {
        var car = carrier(), withBall = p === car;
        var f = Math.floor(p.at * 9);
        if (p.anim === "celebrate") return [SPR.celebrate, f % 2];
        if (p.dive > 0) return [withBall ? SPR.diveBall : SPR.dive, Math.min(2, Math.floor((0.32 - p.dive) / 0.11))];
        if (p.down > 0 || (S.phase === "dead" && p === (S.res && S.res.car) && S.res.kind !== "td" && S.res.kind !== "pick6")) {
            if (p.slideT) return [SPR.slide, Math.min(6, Math.floor(p.at * 12))];
            return [withBall ? SPR.fallBall : SPR.fall, p.at > 0.15 ? 1 : 0];
        }
        if (p === S.O.QB && S.phase === "live" && p.anim === "throw" && p.at < 0.25) return [SPR.qbThrow, 0];
        if (p === S.O.QB && S.phase === "live" && withBall && (S.qb.mode === "read")) return [SPR.qbAim, 3];
        var sp = hyp(p.vx, p.vy);
        if (p.eng) return [SPR.stand, 1];
        if (sp > 22) {
            if (p === S.O.QB && withBall && S.qb.mode === "drop") return [SPR.qbWalk, Math.floor(p.at * 5) % 2];
            return [withBall ? SPR.runBall : SPR.run, Math.floor(p.at * 2.2) % 6];
        }
        if (withBall) return [SPR.standBall, 0];
        return [SPR.stand, S.phase === "live" ? 0 : p.frame0];
    }
    function draw(c) {
        if (!S || !S.d) return;
        var showLines = S.phase !== "dead";
        if (showLines) {
            drawLine(c, losX(), "#3d8bff", 0.75);
            if (S.spot + S.togo < 50) drawLine(c, spotX(S.spot + S.togo), "#ffd400", 0.8);
        }
        var A = S.all.slice().sort(function (a, b) { return a.y - b.y; });
        var sh = cspr("sh", 22, 8, function (g) { g.fillStyle = "rgba(0,0,0,0.32)"; g.beginPath(); g.ellipse(11, 4, 10, 3.4, 0, 0, 6.2832); g.fill(); });
        var pre = S.phase === "call" || S.phase === "presnap" || S.phase === "presnap0";
        var rb = ring("rgb(56,132,255)"), rr = ring("rgb(255,52,52)");
        A.forEach(function (p) {
            if (sh >= 0) _9s(c, sh, 0, p.x, p.y + 1, 2, 2, 0, 16777215, 1);
            if (p.side === "D" && !S.turn || (S.turn && p === S.user)) {
                if (p === S.user && rr >= 0) _9s(c, rr, 0, p.x, p.y, 2, 2, 0, 16777215, 0.75 + 0.25 * Math.sin(Date.now() / 120));
                else if (pre && S.phase === "presnap" && rb >= 0) _9s(c, rb, 0, p.x, p.y, 2, 2, 0, 16777215, 0.9);
            }
        });
        var tnow = Date.now();
        A.forEach(function (p) {
            var sf = sprFor(p);
            _7g1(p.kit, p.kit);
            _9s(p.kit, sf[0], sf[1], p.x, p.y, 2 * p.face, 2, 0, 16777215, 1);
            _is();
            if (p.star && p.down <= 0 && S.phase !== "dead") {
                var a = (Math.sin(tnow / 200) + 1) / 2;
                var col = p.side === "D" ? 255 : 65535;
                _9s(c, SPR.star, 0, p.x, p.y - 40, 2, 2, 0, col, 0.35 + a * 0.65);
            }
        });
        var b = S.ball;
        if (b && (b.st === "air" || b.st === "loose" || (b.st === "dead" && !b.h))) {
            if (sh >= 0) _9s(c, sh, 0, b.x, b.y, 0.8, 1.2, 0, 16777215, 0.8);
            _9s(c, SPR.ball, Math.floor(tnow / 70) % 4, b.x, b.y - b.z - 6, 2, 2, 0, 16777215, 1);
        }
    }

    /* ======================================================================
       Screens: play call, banners, hints
       ====================================================================== */
    var UI = null;
    function css() {
        if (document.getElementById("rb-def-css")) return;
        var F = "'RBKanitBI','Arial Black',sans-serif", C = "'RBSairaC','Arial Narrow',sans-serif";
        var s =
            "#rb-def{position:fixed;inset:0;z-index:60;pointer-events:none;display:flex;align-items:center;justify-content:center;color:#fff;font-family:" + C + ";user-select:none;-webkit-user-select:none}" +
            "#rb-def .st{position:relative;width:960px;height:540px;flex:none}" +
            "#rb-def .bn{position:absolute;left:50%;top:62px;transform:translateX(-50%) skewX(-10deg);min-width:260px;padding:8px 28px 9px;text-align:center;" +
            "background:linear-gradient(180deg,rgba(13,20,38,.92),rgba(6,10,20,.92));border-left:4px solid #e1263c;box-shadow:0 10px 28px rgba(0,0,0,.5);opacity:0;transition:opacity .2s}" +
            "#rb-def .bn.on{opacity:1}#rb-def .bn b{display:block;font-family:" + F + ";font-weight:normal;font-size:26px;letter-spacing:1px;transform:skewX(10deg)}" +
            "#rb-def .bn i{display:block;font-style:normal;font-size:13px;letter-spacing:3px;color:#c9d3e6;transform:skewX(10deg)}" +
            "#rb-def .hint{position:absolute;left:50%;bottom:74px;transform:translateX(-50%);padding:7px 18px;font-size:14px;letter-spacing:2.5px;background:rgba(5,9,18,.82);" +
            "border:1px solid rgba(255,255,255,.18);white-space:nowrap;opacity:0;transition:opacity .2s}#rb-def .hint.on{opacity:1}" +
            "#rb-def .hint em{font-style:normal;color:#ff6b6b}#rb-def .hint u{text-decoration:none;color:#6fb0ff}" +
            "#rb-def .pc{position:absolute;left:24px;right:24px;bottom:14px;height:300px;pointer-events:auto;background:linear-gradient(170deg,rgba(17,26,46,.95),rgba(7,11,22,.96) 70%);" +
            "border:1px solid rgba(255,255,255,.14);box-shadow:0 20px 50px rgba(0,0,0,.6);transform:translateY(330px);transition:transform .28s cubic-bezier(.2,.8,.2,1)}" +
            "#rb-def .pc.on{transform:none}#rb-def .pc::before{content:'';position:absolute;left:0;top:0;right:0;height:4px;background:linear-gradient(90deg,#1f5bff,#e1263c,#e9a40c)}" +
            "#rb-def .hd{position:absolute;left:20px;right:20px;top:14px;height:30px;display:flex;align-items:center;gap:12px}" +
            "#rb-def .hd .tag{padding:3px 12px;font-size:12px;letter-spacing:3px;background:#e1263c;transform:skewX(-12deg)}#rb-def .hd .tag i{display:inline-block;font-style:normal;transform:skewX(12deg)}" +
            "#rb-def .hd b{font-family:" + F + ";font-weight:normal;font-size:22px;letter-spacing:.5px}" +
            "#rb-def .hd span{font-size:14px;letter-spacing:2px;color:#aebbd3}" +
            "#rb-def .hd .sim{margin-left:auto;pointer-events:auto;font-family:" + C + ";font-size:12px;letter-spacing:2px;color:#c6cfdd;background:transparent;border:1px solid rgba(255,255,255,.3);padding:5px 12px;cursor:pointer}" +
            "#rb-def .hd .sim:hover{border-color:#fff;color:#fff}" +
            "#rb-def .grid{position:absolute;left:20px;right:20px;top:52px;display:grid;grid-template-columns:repeat(4,1fr);gap:8px}" +
            "#rb-def .card{height:62px;padding:7px 10px;background:rgba(255,255,255,.06);border:1px solid rgba(255,255,255,.08);cursor:pointer;position:relative;overflow:hidden;transition:background .12s}" +
            "#rb-def .card:hover{background:rgba(255,255,255,.12)}#rb-def .card.on{background:#fff;color:#0a0f1a;border-color:#fff}" +
            "#rb-def .card b{display:block;font-family:" + F + ";font-weight:normal;font-size:15px;letter-spacing:.4px}" +
            "#rb-def .card small{display:block;font-size:11px;line-height:1.25;color:#9aa6bd;margin-top:2px;max-height:28px;overflow:hidden}#rb-def .card.on small{color:#3b4458}" +
            "#rb-def .card em{position:absolute;right:8px;top:7px;font-style:normal;font-size:10px;letter-spacing:2px;padding:1px 6px;background:#1f5bff;color:#fff}" +
            "#rb-def .card em.BLITZ{background:#e1263c}#rb-def .card em.MAN{background:#7a3cff}#rb-def .card em.RUN{background:#e9a40c;color:#111}" +
            "#rb-def .rows{position:absolute;left:20px;right:220px;top:200px;display:grid;grid-template-columns:1fr 1fr;gap:6px 18px}" +
            "#rb-def .row{display:flex;align-items:center;gap:10px}#rb-def .row label{width:84px;flex:none;font-size:12px;letter-spacing:2px;color:#aebbd3}" +
            "#rb-def .seg{display:flex;gap:4px;flex:1}#rb-def .seg button{flex:1;height:26px;border:0;padding:0 3px;cursor:pointer;font-family:" + C + ";font-size:12px;letter-spacing:1px;color:#c6cfdd;background:rgba(255,255,255,.07);transform:skewX(-10deg)}" +
            "#rb-def .seg button span{display:inline-block;transform:skewX(10deg);white-space:nowrap}#rb-def .seg button:hover{background:rgba(255,255,255,.16);color:#fff}" +
            "#rb-def .seg button.on{background:#fff;color:#0a0f1a}" +
            "#rb-def .go{position:absolute;right:20px;bottom:18px;width:180px;height:74px;font-family:" + F + ";font-size:24px;color:#0a0f1a;background:#fff;border:0;cursor:pointer;transform:skewX(-10deg);box-shadow:0 6px 18px rgba(0,0,0,.45)}" +
            "#rb-def .go i{display:inline-block;font-style:normal;transform:skewX(10deg)}#rb-def .go small{display:block;font-family:" + C + ";font-size:11px;letter-spacing:2px;color:#556}" +
            "#rb-def .go:hover{filter:brightness(1.08)}";
        var st = document.createElement("style"); st.id = "rb-def-css"; st.textContent = s; document.head.appendChild(st);
    }
    function ui() {
        if (UI) return UI;
        css();
        var root = document.createElement("div"); root.id = "rb-def";
        root.innerHTML = '<div class="st"><div class="bn"><b></b><i></i></div><div class="hint"></div><div class="pc"></div></div>';
        document.body.appendChild(root);
        UI = { root: root, st: root.querySelector(".st"), bn: root.querySelector(".bn"), hint: root.querySelector(".hint"), pc: root.querySelector(".pc"), bnT: null };
        var fit = function () { var s = Math.min(window.innerWidth / 960, window.innerHeight / 540); UI.st.style.transform = "scale(" + s + ")"; };
        fit(); window.addEventListener("resize", fit);
        UI.pc.addEventListener("pointerdown", function (e) { e.stopPropagation(); });
        UI.pc.addEventListener("click", function (e) {
            e.stopPropagation();
            var t = e.target.closest("[data-k]"); if (!t || !S) return;
            var k = t.getAttribute("data-k"), v = t.getAttribute("data-v");
            if (k === "play") S.call.play = v;
            else if (k === "dis") S.call.dis = v;
            else if (k === "sim") { endDrive("sim"); return; }
            else if (k === "go") { callDone(); return; }
            else { S.call.adj[k] = v === "true" ? true : (v === "false" ? false : v); }
            try { _AB(5, 1, false); } catch (x) { }
            uiCall();
        });
        return UI;
    }
    function uiBanner(t, sub, secs) {
        ui(); UI.bn.querySelector("b").textContent = t; UI.bn.querySelector("i").textContent = sub || "";
        UI.bn.classList.add("on"); clearTimeout(UI.bnT);
        UI.bnT = setTimeout(function () { UI.bn.classList.remove("on"); }, (secs || 1.4) * 1000);
    }
    function uiHint(html) { ui(); UI.hint.innerHTML = html; UI.hint.classList.toggle("on", !!html); }
    function ordinal(n) { return ["", "1ST", "2ND", "3RD", "4TH"][n] || n + "TH"; }
    function spotText(sp) {
        var y = Math.round(50 - Math.abs(sp));
        if (y >= 50) return "MIDFIELD";
        return (sp < 0 ? S.offName : S.defName).toUpperCase().slice(0, 12) + " " + y;
    }
    function uiCall() {
        ui();
        var call = S.call, h = "";
        var dd = ordinal(S.down) + " & " + (S.spot + S.togo >= 50 ? "GOAL" : S.togo);
        h += '<div class="hd"><div class="tag"><i>DEFENSE</i></div><b>' + dd + '</b><span>' + spotText(S.spot) + " · " + S.offName.toUpperCase() + " BALL</span>" +
             '<button class="sim" data-k="sim">SIM REST OF DRIVE</button></div>';
        h += '<div class="grid">';
        DPLAYS.forEach(function (p, i) {
            h += '<div class="card' + (call.play === p.k ? " on" : "") + '" data-k="play" data-v="' + p.k + '"><em class="' + p.t + '">' + p.t + "</em><b>" + (i + 1) + ". " + p.n + "</b><small>" + p.d + "</small></div>";
        });
        h += "</div><div class=\"rows\">";
        ADJ.forEach(function (a) {
            h += '<div class="row"><label>' + a.n + '</label><div class="seg">';
            a.o.forEach(function (o) { h += '<button class="' + (String(call.adj[a.k]) === String(o[0]) ? "on" : "") + '" data-k="' + a.k + '" data-v="' + o[0] + '"><span>' + o[1] + "</span></button>"; });
            h += "</div></div>";
        });
        h += '<div class="row"><label>DISGUISE</label><div class="seg">';
        DISG.forEach(function (o) { h += '<button class="' + (call.dis === o[0] ? "on" : "") + '" data-k="dis" data-v="' + o[0] + '"><span>' + o[1] + "</span></button>"; });
        h += "</div></div></div>";
        h += '<button class="go" data-k="go"><i>READY<small>ENTER</small></i></button>';
        UI.pc.innerHTML = h;
        UI.pc.classList.add("on");
        // show the look you picked right away so you can see it on the field
        alignDefense(lookFor(call));
    }
    function callDone() {
        if (!S || S.phase !== "call") return;
        try { _AB(5, 1, false); } catch (x) { }
        UI.pc.classList.remove("on");
        alignDefense(lookFor(S.call));
        S.phase = "presnap"; S.t = 0; S.pickT = -1; S.user = null;
        var touch = W.matchMedia && W.matchMedia("(pointer: coarse)").matches;
        uiHint(touch ? "TAP A <u>DEFENDER</u> TO CONTROL HIM · HE TURNS <em>RED</em>"
                     : "CLICK A <u>DEFENDER</u> TO CONTROL HIM · <em>WASD</em> MOVE · <em>SPACE</em> DIVE · <em>E</em> SWITCH");
    }
    function uiHide() {
        if (!UI) return;
        UI.pc.classList.remove("on"); UI.hint.classList.remove("on"); UI.bn.classList.remove("on");
    }

    /* ---- input ---- */
    function nearDefender(w, maxd) {
        var best = null, bd = maxd;
        S.all.forEach(function (p) { if (p.side !== "D") return; var dd = hyp(p.x - w.x, (p.y - 14) - w.y); if (dd < bd) { bd = dd; best = p; } });
        return best;
    }
    W.addEventListener("keydown", function (e) {
        if (!S) return;
        var k = (e.key || "").toLowerCase();
        if (document.getElementById("rb-set") && document.getElementById("rb-set").style.display === "flex") return;
        K[k] = true;
        if (S.phase === "call") {
            if (k >= "1" && k <= "8") { S.call.play = DPLAYS[+k - 1].k; uiCall(); }
            if (k === "enter") callDone();
        } else if (S.phase === "presnap") {
            if (k === "enter" || k === " ") { if (!S.user) selectUser(S.Dn.MLB); S.pickT = S.t - 0.5; }
        } else if (S.phase === "live") {
            if (k === " ") userDive();
            if (k === "e" || k === "q") userSwitch();
        }
        if (/^(w|a|s|d|e|q| |arrowup|arrowdown|arrowleft|arrowright)$/.test(k)) e.preventDefault();
    }, true);
    W.addEventListener("keyup", function (e) { K[(e.key || "").toLowerCase()] = false; }, true);
    W.addEventListener("blur", function () { K = {}; PTR.down = false; });
    W.addEventListener("pointerdown", function (e) {
        if (!S || e.target.closest && e.target.closest("#rb-def .pc, #rb-set, #rb-hit")) return;
        if (S.phase === "call") return;
        var w = toWorld(e.clientX, e.clientY), now = Date.now();
        PTR.down = true; PTR.sx = e.clientX; PTR.sy = e.clientY; PTR.t0 = now; PTR.moveOk = true;
        if (S.phase === "presnap") { var p = nearDefender(w, 30); if (p) { selectUser(p); try { _AB(5, 1, false); } catch (x) { } } PTR.moveOk = false; return; }
        if (S.phase === "live") {
            var q = nearDefender(w, 16);
            PTR.cand = (q && q !== S.user && !S.turn) ? q : null;    // a quick tap on a teammate switches to him
            PTR.x0 = e.clientX; PTR.y0 = e.clientY;
            if (now - PTR.lastTap < 280) userDive();
            PTR.lastTap = now;
        }
    }, true);
    W.addEventListener("pointermove", function (e) { if (PTR.down) { PTR.sx = e.clientX; PTR.sy = e.clientY; PTR.moveOk = true; } }, true);
    W.addEventListener("pointerup", function (e) {
        if (S && S.phase === "live" && PTR.down && PTR.cand && Date.now() - PTR.t0 < 230 && hyp(e.clientX - PTR.x0, e.clientY - PTR.y0) < 14) {
            S.user = PTR.cand; try { _AB(5, 1, false); } catch (x) { }
        }
        PTR.down = false; PTR.cand = null;
    }, true);
    W.addEventListener("pointercancel", function () { PTR.down = false; }, true);

    /* ======================================================================
       Red stars over the CPU's star defenders while you have the ball
       ====================================================================== */
    var STAR = { key: "", ids: {} };
    function dfIsStar(c, dm) {
        var uid = teamUid(c, c._No ? 0 : 1);
        var key = uid + ":" + c._aE1;
        if (STAR.key !== key) { STAR.key = key; STAR.ids = {}; }
        if (STAR.ids[dm.id] === undefined) {
            var all = _Qm(103) || [], same = [];
            for (var i in all) if (all.hasOwnProperty(i) && all[i]._4r == dm._4r) same.push(all[i]);
            same.sort(function (a, b) { return a.y - b.y; });
            var ros = pickPos((W.RB_ROSTERS && RB_ROSTERS[String(uid)]) || [], +dm._4r, same.length);
            for (var j = 0; j < same.length; j++) STAR.ids[same[j].id] = rating(ros[j]) >= 9;
            if (STAR.ids[dm.id] === undefined) STAR.ids[dm.id] = false;
        }
        return STAR.ids[dm.id];
    }
    var o7g1 = W._7g1;
    W._7g1 = function (dm, em) {
        if (!S && dm && dm._4r >= 6 && dm._4r <= 9 && dm._lk2 !== undefined && dm.id !== undefined) {
            try {
                var c = _Qm(99)[0];
                var bc = _Jm(dm, em, global._Rw);
                if (c && bc && (bc._qA == 0 || bc._qA == 2) && dfIsStar(c, dm)) {
                    var a = (Math.sin(Date.now() / 200) + 1) / 2;
                    _9s(dm, SPR.star, 0, dm.x, dm.y - (+dm._mk2 || 0) - (+dm._Ts || 0) - 6, dm._bn, dm._cn, 0, 255, a);
                }
            } catch (x) { }
        }
        return o7g1(dm, em);
    };

    /* ======================================================================
       Hooks
       ====================================================================== */
    var o1E1 = W._1E1, oxG1 = W._xG1, oyJ1 = W._yJ1, osb2 = W._sb2, oE1 = W._oE1;
    var last = 0;
    W._1E1 = function (dm, em) {
        if (S) return;                                           // a live drive is on: the drive text waits
        if (dm && dm._3C == 3 && dm._Mo != dm._No && dm._aE1 !== D.simDrive && enabled(dm)) {
            try { if (startDrive(dm)) return; } catch (err) { bail(err); return; }
        }
        return o1E1(dm, em);
    };
    W._xG1 = function (dm, em) {
        if (S && !D.ticking && dm === S.c) {
            var now = performance.now(), dt = last ? Math.min(0.05, (now - last) / 1000) : 1 / 60;
            last = now;
            try { for (var k = 0; k < (D.speed | 0 || 1) && S; k++) step(dt); } catch (err) { bail(err); }
        } else if (!S) last = 0;
        return oxG1(dm, em);
    };
    if (typeof oyJ1 === "function") W._yJ1 = function (dm, em) { if (S) return; return oyJ1(dm, em); };
    /* the game's camera re-aims itself every frame from the field position; during a live drive it uses ours */
    var oW52 = W._W52, oF52 = W._F52;
    W._W52 = function (cm, x, y) { if (S && S.d && cm === cam()) { x = S.camX; y = S.camY; } return oW52(cm, x, y); };
    W._F52 = function (cm, w, h) { if (S && S.d && cm === cam()) { w = S.vw; h = S.vh; } return oF52(cm, w, h); };
    W._sb2 = function (dm, em) {
        osb2(dm, em);
        if (S) { try { draw(dm); } catch (err) { bail(err); } }
    };
    console.log("[RB mod] playable defense ready");
})();
