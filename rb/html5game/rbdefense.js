/* ===========================================================================
   Retro Bowl mod: PLAYABLE DEFENSE, run by the game's own play engine
   (loaded right after RetroBowl.js)

   When the CPU has the ball, the game used to simulate its drive with text.
   Now the CPU's drive is played in the real engine, exactly like your own
   offense: same players, animations, blocking, tackling, catches, camera,
   down & distance and clock. The trick:
     - the CPU's offense is driven by an AI "player" that feeds the engine the
       same inputs you would (touch to snap, drag back and release to throw,
       touch the back to hand off, W/S to make the runner cut),
     - your own touches and keys go to the defender you picked instead.
   You call a defense (coverage, blitzes), adjustments and a disguise; every
   defender gets a blue ring before the snap; tap/click one and his ring
   turns red. Computer: WASD/arrows move, E or Space switches to the man
   nearest the ball. Phone/iPad: hold and drag, he runs to your finger.

   Also: red stars over star defenders (the CPU's while you have the ball,
   yours on defense) and yellow stars over the CPU's star skill players.

   Hooks (wrapping functions the game calls by name):
     _1E1  drive flow            _v11  sets up each play       _pG1  every frame of a live play
     _qA1  each player's move    _sb2  the field (rings)       _7g1  player colours (stars)
     __w _zB _GA1 _Kw _Nw _rt1 _st1 _ts1 _vs1 and the view's mouse position: the inputs
   =========================================================================== */
(function () {
    "use strict";
    var W = window;
    var NEED = ["_1E1", "_v11", "_qA1", "_pG1", "_sb2", "_7g1", "__w", "_zB", "_GA1", "_ts1", "_vs1", "_R71", "_it1"];
    for (var n = 0; n < NEED.length; n++) if (typeof W[NEED[n]] !== "function") { console.log("[RB def] missing " + NEED[n]); return; }

    var YD = 20, MID = 1300, TOP = 150, BOT = 452, CY = 301;
    var E = W.RB_DEF = {
        on: false, c: null, g: null, userDir: 1, phase: "", t0: 0, userId: -4, simDrive: -99, err: null, log: [], auto: false,
        call: { play: "c3", adj: { cov: "norm", rush: "norm", spy: false }, dis: "none" }, lastCall: null,
        A: { down: false, press: 0, sx: 240, sy: 135, wx: 0, wy: 0, keys: {} },
        tend: { calls: 0, blitz: 0, man: 0 }, debug: {}, prev: {}, vel: {}, assign: {}
    };
    var A = E.A;

    function clamp(v, a, b) { return v < a ? a : (v > b ? b : v); }
    function hyp(x, y) { return Math.sqrt(x * x + y * y); }
    function chance(p) { return Math.random() < p; }
    function now() { return performance.now(); }
    function pickW(list) { var t = 0, i; for (i = 0; i < list.length; i++) t += list[i][1]; var r = Math.random() * t; for (i = 0; i < list.length; i++) { r -= list[i][1]; if (r <= 0) return list[i][0]; } return list[0][0]; }
    function say(s) { E.log.push(s); E.logN = (E.logN || 0) + 1; if (E.log.length > 80) E.log.shift(); }
    function fail(err) { E.err = String(err && err.stack || err); console.log("[RB def] " + E.err); }
    function rating(e) { try { return rbEntryRating(e); } catch (x) { return 5; } }
    function insts(o) { var r = [], L; try { L = _Qm(o) || []; } catch (x) { return r; } for (var k in L) if (L.hasOwnProperty(k)) r.push(L[k]); return r; }
    function byId(id) { try { return (id > 0 && _2a1(id)) ? _Jm(E.c, E.c, id) : null; } catch (x) { return null; } }
    function ball() { try { return _2a1(global._Rw) ? _Jm(E.c, E.c, global._Rw) : null; } catch (x) { return null; } }
    function dir() { return (+E.c._uW || 1) >= 0 ? 1 : -1; }                // which way the CPU is going (during its drive)
    function los() { return +E.c._Vg1 || MID; }
    function depth(p) { return (p.x - los()) * dir() / YD; }                  // yards past the line
    function role(p) { return +p._4r; }
    function of() { return insts(102); }
    function df() { return insts(103); }
    function qb() { var L = of(); for (var i = 0; i < L.length; i++) if (role(L[i]) === 1) return L[i]; return null; }

    /* ======================================================================
       Rosters, skin tones
       ====================================================================== */
    /* the CPU's players as real records (the engine otherwise hands its offense your roster), made once and reused */
    var CPU_P = {};
    function cpuPlayer(uid, e) {
        if (!e || !e[2] || typeof rbMakePlayer !== "function") return -4;          // a filler spot (the roster ran out): no name
        if (e[9] !== undefined && e[9] !== null && +e[9] > 0) return e[9];          // already a record (your own team's roster)
        var key = uid + ":" + e[0] + ":" + e[1] + " " + e[2];
        if (CPU_P[key] > 0) { try { _yn(CPU_P[key], "condition", 100); } catch (x) { } return CPU_P[key]; }   // fresh every play: no injury carry-over
        try { var g = E.g, m = rbMakePlayer(g, g, e, uid); _yn(m, "condition", 100); CPU_P[key] = m; return m; } catch (x) { return -4; }
    }
    function labelFor(p, e) {
        var pos = ""; try { pos = String(_Yy(p, p, e[0])); } catch (x) { pos = ["", "QB", "RB", "TE", "WR", "OL"][e[0]] || ""; }
        return String(e[1] || "").charAt(0) + "." + e[2] + " [" + pos + "]";
    }
    function teamUid(c, i) { try { return _5n(c._My[i], "uid"); } catch (x) { return -1; } }
    function teamName(c, i) { try { return String(_5n(c._My[i], "name")); } catch (x) { return "CPU"; } }
    function rosterFor(uid, g) {
        try {
            if (g && uid == g._Er && g._sp) {
                var n = _1n(g._sp), out = [];
                for (var i = 0; i < n; i++) {
                    var p = _4n(g._sp, i), cond = +_5n(p, "condition");
                    if (cond === cond && cond <= 0) continue;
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
    var SKIN = [[0.93, 0.76, 0.6], [0.73, 0.53, 0.34], [0.36, 0.2, 0.14]];
    function setSkin(p, e) {
        var s = e && e[7] ? e[7][0] | 0 : 1, t = SKIN[clamp(s, 0, 2)];
        try {
            var col = _Zx1(p, p, s), r = __x1(col) / 255, g = _0y1(col) / 255, b = _1y1(col) / 255;
            if (r === r && g === g && b === b) t = [r, g, b];
        } catch (x) { }
        p._eg1 = t[0]; p._fg1 = t[1]; p._gg1 = t[2];
    }

    /* ======================================================================
       Playbook
       ====================================================================== */
    var DPLAYS = [
        { k: "c2", n: "COVER 2", t: "ZONE", d: "Two deep halves, corners sit in the flats.", look: { hi: 2 } },
        { k: "t2", n: "TAMPA 2", t: "ZONE", d: "Cover 2, but the middle backer runs the seam.", look: { hi: 2 } },
        { k: "c3", n: "COVER 3", t: "ZONE", d: "Three deep thirds, four underneath.", look: { hi: 1 } },
        { k: "c4", n: "QUARTERS", t: "ZONE", d: "Four deep, three under. No deep ball.", look: { hi: 2 } },
        { k: "c6", n: "COVER 6", t: "ZONE", d: "Quarters to the tight end, Cover 2 away.", look: { hi: 2 } },
        { k: "c1", n: "COVER 1", t: "MAN", d: "Man across the board, one safety deep.", look: { hi: 1 } },
        { k: "m2", n: "2 MAN", t: "MAN", d: "Tight man underneath, two safeties over the top.", look: { hi: 2 } },
        { k: "pv", n: "PREVENT", t: "DEEP", d: "Rush three, everyone deep. No big play late.", look: { hi: 2, prev: true } },
        { k: "c0", n: "COVER 0 BLITZ", t: "BLITZ", d: "Six coming, man everywhere, nobody deep.", look: { hi: 0, blitz: true } },
        { k: "fz", n: "FIRE ZONE", t: "BLITZ", d: "A backer and a safety blitz, three deep.", look: { hi: 1, blitz: true } },
        { k: "nb", n: "NICKEL BLITZ", t: "BLITZ", d: "A DB off the edge, man with one deep.", look: { hi: 1 } },
        { k: "rs", n: "RUN STOP", t: "RUN", d: "Everyone in the box, backers attack the line.", look: { hi: 0 } }
    ];
    var PKEYS = ["1", "2", "3", "4", "5", "6", "7", "8", "9", "0", "-", "="];
    var DMAP = {}; DPLAYS.forEach(function (p) { DMAP[p.k] = p; });
    var ADJ = [
        { k: "cov", n: "COVERAGE", o: [["press", "PRESS"], ["norm", "NORMAL"], ["off", "OFF"]] },
        { k: "rush", n: "PASS RUSH", o: [["contain", "CONTAIN"], ["norm", "NORMAL"], ["crash", "CRASH"]] },
        { k: "spy", n: "SPY THE QB", o: [[false, "OFF"], [true, "ON"]] }
    ];
    var DISG = [["none", "NONE"], ["blitz", "SHOW BLITZ"], ["2high", "SHOW 2-HIGH"], ["press", "SHOW PRESS"]];

    /* ======================================================================
       Drive start / stop
       ====================================================================== */
    /* CPU vs CPU (Exhibition): both teams are played by the AI, live, and you just watch */
    function watchOn() { try { return typeof RB_EX !== "undefined" && RB_EX.on && !!RB_EX.cvc; } catch (x) { return false; } }
    function enabled(c) {
        try {
            var g = _Jm(c, c, 92);
            if (g._LF) return false;                                 // practice
            if (_4C(c, c)) return false;                             // the game is simming everything
            if (watchOn()) return true;
            if (_5n(c._My[c._Mo ? 1 : 0], "uid") == g._Er) return false;
            var cur = (typeof rbSetCur === "function") ? rbSetCur() : {};
            return cur.def !== false;
        } catch (x) { return false; }
    }
    function engStart(c) {
        var g = _Jm(c, c, 92);
        // everything that could fail happens first; the field direction is only flipped once it's all in place
        var offI = c._Mo ? 1 : 0, defI = offI ? 0 : 1;
        var offUid = teamUid(c, offI), defUid = teamUid(c, defI);
        var offName = teamName(c, offI), defName = teamName(c, defI);
        var offR = rosterFor(offUid, g), defR = rosterFor(defUid, g);
        E.c = c; E.g = g; E.lastRead = null;
        E.offI = offI; E.defI = defI; E.offUid = offUid; E.defUid = defUid; E.offName = offName; E.defName = defName; E.offR = offR; E.defR = defR;
        E.userDir = c._uW; c._uW = -c._uW; E.flipped = c;            // the engine sets plays up for the team going this way
        E.on = true; E.phase = "setup";
        c._mE1 = "";
        c._qA = 2;                                                   // a live play, the same way your own drives start
        installView();
        ui(); uiBanner(E.offName.toUpperCase() + " BALL", watchOn() ? "CPU VS CPU" : "YOUR DEFENSE IS UP", 1.8);
        say("start " + E.offName + " at " + c._r11);
        return true;
    }
    /* if a drive ever ends without the direction being put back, put it back (otherwise the field plays mirrored) */
    function unflip() { if (E.flipped) { try { E.flipped._uW = E.userDir; } catch (x) { } E.flipped = null; say("direction restored"); } }
    function engStop(why) {
        if (!E.on) { unflip(); return; }
        E.c._uW = E.userDir; E.flipped = null;
        E.on = false; E.phase = ""; E.userId = -4;
        inputClear(); uiHide();
        say("stop: " + why);
    }
    /* CPU vs CPU: your side's offense, played by the same AI as the CPU's (the defense is the game's own) */
    function aoBegin(c) {
        var g = _Jm(c, c, 92), offI = c._Mo ? 1 : 0, defI = offI ? 0 : 1;
        var offUid = teamUid(c, offI), offR = rosterFor(offUid, g);
        E.c = c; E.g = g; E.offI = offI; E.defI = defI; E.offUid = offUid; E.defUid = teamUid(c, defI);
        E.offName = teamName(c, offI); E.defName = teamName(c, defI); E.offR = offR;
        installView();                                              // the AI's touch has to work even if your side has the ball first
        E.ao = true;
    }
    function aoEnd(why) { if (!E.ao) return; E.ao = false; E.phase = ""; inputClear(); say("ao stop: " + why); }
    function aoSetup() {
        var c = E.c;
        E.phase = "aopre"; E.t0 = now(); E.userId = -4; E.snapT = 0; E.qb = null; E.assign = {}; E.prev = {}; E.vel = {};
        E.dl = diffLevel(); E.jk = {}; E.lastRead = null;
        inputClear();
        var O = of().sort(function (a, b) { return a.y - b.y; });
        var qbE = pickPos(E.offR, 1, 1)[0], rbE = pickPos(E.offR, 2, 1)[0], teE = pickPos(E.offR, 3, 1)[0];
        var wrE = pickPos(E.offR, 4, 3), olE = pickPos(E.offR, 5, 6), wi = 0, oi = 0;
        O.forEach(function (p) {                                      // their names and faces are already the game's own; the AI just needs their ratings
            var r = role(p), e = r === 1 ? qbE : r === 2 ? rbE : r === 3 ? teE : r === 4 ? wrE[wi++ % 3] : olE[oi++ % 6];
            p.rbE = e; p.rbStar = r <= 4 && rating(e) >= 9;
        });
        E.down = +c._Oo; E.togo = +c._ky; E.spot = +c._r11;
    }
    function clearPlay() {                                           // take the play's players and ball off the field
        [102, 103, 105, 106].forEach(function (o) { insts(o).forEach(function (p) { try { _wz(p); } catch (x) { } }); });
    }
    function simRest() {
        var c = E.c;
        engStop("sim");
        clearPlay();
        E.simDrive = c._aE1; c._qA = 1; c._3C = 4; o1E1(c, c);
    }

    /* fourth down: kick, punt or go */
    /* the game's difficulty as 0 (Easy) .. 1 (Extreme): it sets how sharp the CPU offense is against you */
    function diffLevel() {
        var g = E.g || {}, q = +g._3Q;
        if (!(q >= 1)) return clamp(0.4 + (+g._Q41 || 0) * 0.06, 0, 1);        // Dynamic: follows the game's own rating
        return [0.4, 0.1, 0.4, 0.7, 1][Math.min(4, Math.round(q))];
    }
    /* the clock and the score, from the offense's side */
    function gameState() {
        var c = E.c, sp = +c._r11;
        return { sp: sp, tg: +c._ky, dn: +c._Oo, q: +c._rV || 1, secs: (+c._yt1 || 0) * 60 + (+c._zt1 || 0),
                 diff: (+c._fE1[E.offI] || 0) - (+c._fE1[E.defI] || 0), fg: 50 - sp + 17 };   // fg: how long the kick would be
    }
    /* 4th down, like a coach who knows the clock: take the points when they help, go for it when only a touchdown will do */
    function fourthDown() {
        var s = gameState(), inR = s.fg <= 52, longR = s.fg <= 57, late = s.q >= 4;
        if (late && s.secs <= 420) {
            if (s.diff < -3) {                                        // a field goal doesn't save them
                if (s.secs <= 240 || s.diff < -10) return "go";
                return inR ? "fg" : (s.tg <= 2 && s.sp >= -10 ? "go" : "punt");
            }
            if (s.diff <= 0) {                                        // a field goal ties it or wins it
                if (inR || (longR && s.secs <= 90)) return "fg";
                if (s.secs <= 120) return "go";
                return s.tg <= 1 && s.sp >= 0 ? "go" : "punt";
            }
            if (inR) return "fg";                                     // ahead: points and the clock both help
            return s.tg <= 1 && s.sp >= 10 && s.secs <= 120 ? "go" : "punt";
        }
        if (s.q === 2 && s.secs <= 40 && longR) return "fg";
        if (inR) return (s.tg <= 1 && s.sp >= 45 && chance(0.4)) ? "go" : "fg";
        if (s.tg <= 1 && s.sp >= -5 && chance(0.55)) return "go";
        if (s.tg <= 2 && s.sp >= 5 && chance(0.4)) return "go";
        return "punt";
    }
    /* any down: the half or the game is about to run out, kick it now while there's time */
    /* prevent, only when it's needed: the offense needs a long touchdown (or a long field goal won't do) with the clock nearly gone */
    function needPrevent() {
        var s = gameState();
        var endHalf = s.q === 2 && s.secs <= 25 && s.fg > 57;                               // a heave to end the half, out of kicking range
        var endGame = s.q >= 4 && s.secs <= 75 && s.diff <= -4 && s.diff >= -8 && s.sp < 35;   // you're up 4-8, they need a touchdown and they're not close
        var lastSnaps = s.q >= 4 && s.secs <= 15 && s.diff < 0 && s.diff >= -8 && s.fg > 57; // a field goal can't save them from here
        return endHalf || endGame || lastSnaps;
    }
    /* what a defensive coordinator dials up for this down: the card that comes pre-picked (you can always change it) */
    function coachCall() {
        var s = gameState(), r = Math.random();
        if (needPrevent()) return "pv";
        if (s.tg <= 1 || (s.tg <= 2 && s.dn >= 3)) return r < 0.45 ? "rs" : (r < 0.75 ? "c0" : "c1");                  // short yardage
        if (s.sp >= 40) return r < 0.35 ? "c1" : (r < 0.6 ? "m2" : (r < 0.8 ? "c0" : "c6"));                          // red zone: tight coverage
        if (s.dn >= 3 && s.tg >= 8) return r < 0.25 ? "c4" : (r < 0.45 ? "t2" : (r < 0.65 ? "m2" : (r < 0.82 ? "c6" : "fz")));  // 3rd and long: keep it in front, then tackle
        if (s.dn >= 3) return r < 0.25 ? "c1" : (r < 0.45 ? "m2" : (r < 0.65 ? "nb" : (r < 0.82 ? "c3" : "fz")));
        return r < 0.22 ? "c3" : (r < 0.38 ? "c2" : (r < 0.52 ? "t2" : (r < 0.64 ? "c6" : (r < 0.76 ? "c1" : (r < 0.84 ? "c4" : (r < 0.92 ? "rs" : "fz"))))));
    }
    function clockKick() {
        var s = gameState();
        if (!(s.q === 2 || s.q >= 4) || s.secs > 7 || s.fg > 57) return false;
        if (s.q >= 4 && (s.diff < -3 || s.diff > 0)) return false;   // needs a touchdown, or already winning
        return true;
    }

    /* ======================================================================
       Each play
       ====================================================================== */
    function setupPlay() {
        var c = E.c;
        E.phase = "call"; E.t0 = now(); E.userId = -4; E.pickT = 0; E.snapT = 0; E.qb = null; E.assign = {}; E.prev = {}; E.vel = {};
        E.dl = diffLevel(); E.jk = {};
        inputClear();
        // the offense on the field is the CPU's: their faces, their QB's arm, none of your names or stats
        var O = of().sort(function (a, b) { return a.y - b.y; });
        var qbE = pickPos(E.offR, 1, 1)[0], rbE = pickPos(E.offR, 2, 1)[0], teE = pickPos(E.offR, 3, 1)[0];
        var wrE = pickPos(E.offR, 4, 3), olE = pickPos(E.offR, 5, 6), wi = 0, oi = 0;
        O.forEach(function (p) {
            var r = role(p), e = r === 1 ? qbE : r === 2 ? rbE : r === 3 ? teE : r === 4 ? wrE[wi++ % 3] : olE[oi++ % 6];
            var m = cpuPlayer(E.offUid, e);                        // the CPU's real player: his name, his ratings
            p._4q = m; p.rbE = e; p.rbStar = r <= 4 && rating(e) >= 9;
            p._2y1 = m > 0 ? labelFor(p, e) : ""; p._iv1 = m > 0 ? String(e[1] || "").charAt(0) + "." + e[2] : "";
            setSkin(p, e);
            if (r === 1) p._nt1 = 0.085 + e[3] * 0.0038;
        });
        // your defense: your players' faces
        var dl = pickPos(E.defR, 6, 4), lb = pickPos(E.defR, 7, 3), cb = pickPos(E.defR, 8, 2), sf = pickPos(E.defR, 9, 2);
        var lbs = lb.concat([sf[1]]), di = { 6: 0, 7: 0, 8: 0, 9: 0 };
        df().sort(function (a, b) { return a.y - b.y; }).forEach(function (p) {
            var r = role(p), e = r === 6 ? dl[di[6]++ % 4] : r === 7 ? lbs[di[7]++ % 4] : r === 8 ? cb[di[8]++ % 2] : sf[0];
            p.rbE = e; p.rbStar = rating(e) >= 9; p.home = { x: p.x, y: p.y };
            setSkin(p, e);
        });
        E.call = JSON.parse(JSON.stringify(E.lastCall || E.call));
        E.coach = coachCall(); E.call.play = E.coach;                 // the coach's call comes pre-picked: prevent only when it's needed
        E.down = +c._Oo; E.togo = +c._ky; E.spot = +c._r11;
        uiCall();
    }

    /* defenders by job: the engine plays 4 DL, 4 LB, 2 CB, 1 S */
    function slots() {
        var D = df(), s = {};
        var dl = D.filter(function (p) { return role(p) === 6; }).sort(function (a, b) { return a.y - b.y; });
        var lb = D.filter(function (p) { return role(p) === 7; }).sort(function (a, b) { return depth(a) - depth(b); });
        var cb = D.filter(function (p) { return role(p) === 8; }).sort(function (a, b) { return a.y - b.y; });
        var sf = D.filter(function (p) { return role(p) === 9; });
        var box = lb.slice(0, 3).sort(function (a, b) { return a.y - b.y; });
        s.DE1 = dl[0]; s.DT1 = dl[1]; s.DT2 = dl[2]; s.DE2 = dl[dl.length - 1];
        s.WLB = box[0]; s.MLB = box[1]; s.SLB = box[2]; s.SS = lb[3] || sf[1]; s.FS = sf[0] || lb[3];
        s.CB1 = cb[0]; s.CB2 = cb[1] || cb[0];
        var O = of();
        var wr = O.filter(function (p) { return role(p) === 4; }).sort(function (a, b) { return a.y - b.y; });
        s.WR1 = wr[0]; s.WR2 = wr[wr.length - 1];
        s.TE = O.filter(function (p) { return role(p) === 3; })[0] || wr[1];
        s.RB = O.filter(function (p) { return role(p) === 2; })[0];
        s.QB = qb();
        return s;
    }
    function lookFor(call) {
        var base = DMAP[call.play].look, L = { hi: base.hi, blitz: !!base.blitz, press: call.adj.cov === "press", off: call.adj.cov === "off", prev: !!base.prev };
        if (call.dis === "blitz") L.blitz = true;
        if (call.dis === "2high") { L.hi = 2; L.blitz = false; }
        if (call.dis === "press") { L.press = true; L.hi = Math.min(L.hi, 1); }
        return L;
    }
    function place(p, yards, y) { if (!p) return; p.x = los() + dir() * yards * YD; p.y = clamp(y, TOP + 6, BOT - 6); }
    /* line the defense up in the look you chose (what the QB sees before the snap) */
    function showLook() {
        var s = slots(), L = lookFor(E.call), by = +E.c._Xg1 || CY;
        df().forEach(function (p) { if (p.home) { p.x = p.home.x; p.y = p.home.y; } });
        if (L.press) { if (s.WR1) place(s.CB1, 1.1, s.WR1.y + 6); if (s.WR2) place(s.CB2, 1.1, s.WR2.y - 6); }
        else if (L.off) { if (s.WR1) place(s.CB1, 8, s.WR1.y + 6); if (s.WR2) place(s.CB2, 8, s.WR2.y - 6); }
        if (L.hi === 2) { place(s.FS, 13, CY - 88); place(s.SS, 13, CY + 88); }
        else if (L.hi === 1) { place(s.FS, 14, CY); place(s.SS, 6, s.TE ? s.TE.y : by + 40); }
        else { place(s.FS, 6, s.WR1 ? (s.WR1.y + by) / 2 : by - 70); place(s.SS, 5, s.TE ? s.TE.y : by + 40); }
        if (L.blitz) { place(s.WLB, 1.6, by - 24); place(s.SLB, 1.6, by + 24); place(s.MLB, 3, by); }
        if (E.call.play === "rs") { place(s.WLB, 3.2, by - 30); place(s.MLB, 3.5, by); place(s.SLB, 3.2, by + 30); }
        if (L.prev) {                                                 // prevent: the whole back end way off the ball
            if (s.WR1) place(s.CB1, 11, s.WR1.y + 10); if (s.WR2) place(s.CB2, 11, s.WR2.y - 10);
            place(s.FS, 20, CY - 70); place(s.SS, 20, CY + 70); place(s.MLB, 7, by);
        }
    }
    /* what the QB sees before the snap */
    function readLook() {
        var deep = 0, box = 0, press = 0, by = +E.c._Xg1 || CY;
        df().forEach(function (p) {
            if (role(p) === 6) return;
            var d = depth(p);
            if (d > 10) deep++;
            if (d < 3.2 && Math.abs(p.y - by) < 75) box++;
            if (role(p) === 8 && d < 2.2) press++;
        });
        return { hi: Math.min(2, deep), blitz: box >= 2, press: press >= 1, prev: deep >= 4 };
    }
    function assignDefense() {
        var s = slots(), k = E.call.play, adj = E.call.adj, by = +E.c._Xg1 || CY, a = {};
        var z = function (d, y, deep) { return { t: "zone", dx: d, y: y, deep: !!deep }; };
        var m = function (who) { return who ? { t: "man", who: who.id } : null; };
        var rush = { t: "rush" };
        switch (k) {
            case "c2": a.CB1 = z(5, TOP + 42); a.CB2 = z(5, BOT - 42); a.FS = z(15, CY - 88, 1); a.SS = z(15, CY + 88, 1); a.WLB = z(8, by - 62); a.MLB = z(11, by); a.SLB = z(8, by + 62); break;
            case "c4": a.CB1 = z(13, CY - 128, 1); a.FS = z(14, CY - 46, 1); a.SS = z(14, CY + 46, 1); a.CB2 = z(13, CY + 128, 1); a.WLB = z(6, by - 92); a.MLB = z(7, by); a.SLB = z(6, by + 92); break;
            case "c1": a.CB1 = m(s.WR1); a.CB2 = m(s.WR2); a.SS = m(s.TE); a.WLB = m(s.RB); a.MLB = z(9, by); a.SLB = z(7, by + 48); a.FS = z(17, CY, 1); break;
            case "c0": a.CB1 = m(s.WR1); a.CB2 = m(s.WR2); a.SS = m(s.TE); a.MLB = m(s.RB); a.WLB = rush; a.SLB = rush; a.FS = z(8, by); break;
            case "fz": a.DE2 = z(4, BOT - 50); a.WLB = rush; a.SS = rush; a.CB1 = z(15, CY - 118, 1); a.CB2 = z(15, CY + 118, 1); a.FS = z(16, CY, 1); a.MLB = z(7, by); a.SLB = z(6, by - 90); break;
            case "nb": a.SS = rush; a.CB1 = m(s.WR1); a.CB2 = m(s.WR2); a.SLB = m(s.TE); a.WLB = m(s.RB); a.MLB = z(8, by); a.FS = z(17, CY, 1); break;
            case "t2": a.CB1 = z(5, TOP + 42); a.CB2 = z(5, BOT - 42); a.FS = z(15, CY - 94, 1); a.SS = z(15, CY + 94, 1); a.MLB = z(13, CY, 1); a.WLB = z(8, by - 70); a.SLB = z(8, by + 70); break;
            case "m2": a.CB1 = m(s.WR1); a.CB2 = m(s.WR2); a.SLB = m(s.TE); a.WLB = m(s.RB); a.MLB = z(7, by); a.FS = z(16, CY - 88, 1); a.SS = z(16, CY + 88, 1); break;
            case "c6": {
                var teTop = s.TE ? s.TE.y < by : true;              // the strong side is the tight end's
                if (teTop) { a.CB1 = z(13, CY - 128, 1); a.FS = z(14, CY - 46, 1); a.CB2 = z(5, BOT - 42); a.SS = z(15, CY + 88, 1); }
                else { a.CB2 = z(13, CY + 128, 1); a.SS = z(14, CY + 46, 1); a.CB1 = z(5, TOP + 42); a.FS = z(15, CY - 88, 1); }
                a.WLB = z(6, by - 82); a.MLB = z(8, by); a.SLB = z(6, by + 82); break;
            }
            case "pv": a.CB1 = z(17, CY - 125, 1); a.CB2 = z(17, CY + 125, 1); a.FS = z(24, CY - 50, 1); a.SS = z(24, CY + 50, 1); a.MLB = z(12, by, 1); a.WLB = z(9, by - 88); a.SLB = z(9, by + 88); a.DT2 = z(4, by); break;
            case "rs": a.CB1 = m(s.WR1); a.CB2 = m(s.WR2); a.SS = m(s.TE); a.FS = z(10, by); a.WLB = { t: "fill" }; a.MLB = { t: "fill" }; a.SLB = { t: "fill" }; break;
            default: a.CB1 = z(15, CY - 118, 1); a.CB2 = z(15, CY + 118, 1); a.FS = z(16, CY, 1); a.SS = z(6, by + 96); a.WLB = z(7, by - 48); a.MLB = z(8, by); a.SLB = z(7, by + 48);
        }
        if (adj.spy) a[a.MLB && a.MLB.t === "rush" ? "WLB" : "MLB"] = { t: "spy" };
        if (adj.rush === "contain") { if (!a.DE1) a.DE1 = { t: "contain", side: -1 }; if (!a.DE2) a.DE2 = { t: "contain", side: 1 }; }
        if (adj.rush === "crash") ["DE1", "DT1", "DT2", "DE2"].forEach(function (r) { if (!a[r]) a[r] = { t: "rush" }; });
        E.assign = {};
        for (var r in a) if (a[r] && s[r]) E.assign[s[r].id] = a[r];
    }

    /* ======================================================================
       The snap and the CPU quarterback
       ====================================================================== */
    function chooseOffense() {
        var c = E.c, dn = +c._Oo, tg = +c._ky, q = +c._rV || 1, secs = (+c._yt1 || 0) * 60 + (+c._zt1 || 0);
        var diff = (+c._fE1[E.offI] || 0) - (+c._fE1[E.defI] || 0);
        var T = E.tend, blitzy = T.calls >= 4 && T.blitz / T.calls > 0.4;
        var hurry = (q === 2 || q >= 4) && secs < 100 && (diff <= 0 || q === 2), milk = q >= 4 && diff > 0 && secs < 260;
        var pRun = 0.45;
        if (tg >= 8) pRun = 0.24;
        if (tg <= 2) pRun = 0.6;
        if (dn === 3 && tg >= 4) pRun = 0.1;
        if (dn === 4) pRun = tg <= 1 ? 0.55 : 0.12;
        if (hurry) pRun = 0.06;
        if (milk) pRun = 0.75;
        var run = chance(pRun);
        var intent = tg >= 10 ? pickW([["deep", 0.5], ["mid", 0.35], ["quick", 0.15]]) : (tg <= 4 ? pickW([["quick", 0.55], ["mid", 0.35], ["deep", 0.1]]) : pickW([["mid", 0.5], ["quick", 0.3], ["deep", 0.2]]));
        if (blitzy && chance(0.4)) intent = "quick";
        return { run: run, intent: intent, hurry: hurry };
    }
    function doSnap() {
        var c = E.c, B = ball(), s = slots();
        if (!B || !s.QB) return;
        var ao = !!E.ao;
        E.read = readLook();
        var real = ao ? null : DMAP[E.call.play].look;
        E.fooled = !ao && E.call.dis !== "none" && (E.read.blitz !== !!real.blitz || E.read.hi !== real.hi);
        E.off = chooseOffense();
        var qs = s.QB.rbE ? s.QB.rbE[3] : 5;
        E.audible = "";
        if (E.read.blitz && !E.off.run && E.off.intent !== "quick" && chance(0.3 + qs * 0.05)) { E.off.intent = "quick"; E.audible = "HOT ROUTE"; }
        else if (E.read.blitz && E.off.run && chance(0.15 + qs * 0.03)) { E.off.run = false; E.off.intent = "quick"; E.audible = "AUDIBLE"; }
        else if (!E.read.blitz && E.read.hi === 2 && !E.off.run && +c._ky <= 3 && chance(0.25)) { E.off.run = true; E.audible = "AUDIBLE: RUN"; }
        if (E.forceRun) { E.off.run = true; E.audible = ""; }          // test hook
        if (!ao) {
            var T = E.tend, dp = DMAP[E.call.play];
            T.calls++; if (dp.t === "BLITZ") T.blitz++; if (dp.t === "MAN" || E.call.play === "c0" || E.call.play === "nb") T.man++;
            E.lastCall = JSON.parse(JSON.stringify(E.call));
            assignDefense();
        } else E.assign = {};
        // the "touch": on the back for a handoff, anywhere else to start the pass
        var target = E.off.run && s.RB ? s.RB : B;
        A.wx = target.x; A.wy = target.y; A.sx = 240; A.sy = 135; A.down = true; A.press = 2;
        E.phase = "live"; E.snapT = now();
        var dl = E.dl === undefined ? 0.4 : E.dl;
        E.qb = { mode: E.off.run ? "handoff" : "drop", lastEval: 0, skl: qs, recog: (0.22 + (10 - qs) * 0.05) * (1.45 - 0.75 * dl), postDone: false,
                 slow: 1.3 - 0.5 * dl, blind: chance(0.4 * (1 - dl)) };
        E.lastRead = null;                                            // a run: nothing to show after it
        if (!E.off.run) {
            // the pre-snap read: the shell he sees, the box, press or off. A disguise shows him the wrong picture.
            var pc = preCov(E.read), dnS = +c._Oo, tgS = +c._ky;
            var quick = E.read.blitz || (E.read.press && E.read.hi <= 1 && tgS <= 7) || tgS <= 3 || E.off.intent === "quick" && tgS <= 6;
            if (dnS >= 3 && tgS >= 8 && !E.read.blitz) quick = false;                   // 3rd and long: he has to get past the sticks
            var plan = makePlan(pc, E.read.blitz, quick), first = plan.info[0];
            E.qb.plan = plan; E.qb.pre = pc;
            E.qb.dropT = quick ? 0.3 + (10 - qs) * 0.012 : (first && first.I.kind === "deep" ? 0.95 : (first && first.I.kind === "short" ? 0.5 : 0.72));
            // will he see through a disguise once the ball is snapped?
            E.qb.sees = !E.fooled || chance(clamp(0.1 + qs * 0.06 + (dl - 0.4) * 0.5, 0.05, 0.95));
            E.lastRead = { qb: nameOf(s.QB), saw: COVN[pc], quick: quick, first: first ? nameOf(first.r) + " (" + first.I.name + ")" : "", hot: false, fooled: false, seen: false };
        }
        if (E.audible && !watchOn()) uiBanner(E.audible, "", 1);
        E.snaps = (E.snaps || 0) + 1;
        if (watchOn()) uiHint("");
        else if (E.snaps <= 3) {
            var touch = W.matchMedia && W.matchMedia("(pointer: coarse)").matches;
            uiHint(touch ? "HOLD AND DRAG TO RUN · TAP A TEAMMATE TO SWITCH" : "<em>WASD</em> MOVE · <em>E</em> OR <em>SPACE</em> SWITCH TO THE MAN NEAREST THE BALL");
            clearTimeout(E.hintT); E.hintT = setTimeout(function () { uiHint(""); }, 3200);
        } else uiHint("");
        say((ao ? "ao " : "") + "snap: " + (E.off.run ? "run" : "pass " + E.off.intent) + (ao ? "" : " vs " + E.call.play + "/" + E.call.dis) + (E.fooled ? " (fooled)" : ""));
    }

    /* ======================================================================
       The QB's read: where each route is going, what the coverage is
       ====================================================================== */
    function routeOf(r) {                                          // the route the engine gave him, in field spots
        try {
            var P = r._Zs1;
            if (P === undefined || P === null || +P < 0 || !_Ys1(P)) return null;
            var n = _Lz1(P); if (!n) return null;
            var ox = isFinite(+r._4z1) && +r._4z1 ? +r._4z1 : r.x, oy = isFinite(+r._5z1) && +r._5z1 ? +r._5z1 : r.y, flip = oy > 300, pts = [];
            for (var j = 0; j < n; j++) pts.push({ x: ox + _Iz1(P, j), y: flip ? oy - _Kz1(P, j) : oy + _Kz1(P, j) });
            return pts;
        } catch (x) { return null; }
    }
    /* what kind of route it is: how deep the break is and where he goes after it (he keeps running that way) */
    function routeInfo(r) {
        var P = routeOf(r), rr = role(r);
        var I = { kind: "short", vert: false, inside: false, outside: false, back: false, depth: 0, name: rr === 2 ? "checkdown" : "route" };
        if (!P || P.length < 2) return I;
        var a = P[P.length - 2], b = P[P.length - 1], dx = (b.x - a.x) * dir(), dy = b.y - a.y, dmax = 0;
        P.forEach(function (p) { dmax = Math.max(dmax, (p.x - los()) * dir() / YD); });
        I.depth = dmax;
        if (dx > Math.abs(dy) * 1.5) { I.vert = true; I.kind = "deep"; }
        else if (dx < -Math.abs(dy) * 0.5) { I.back = true; I.kind = dmax >= 9 ? "mid" : "short"; }
        else { I.kind = dmax >= 9 ? "mid" : "short"; if ((CY - b.y) * dy > 0) I.inside = true; else I.outside = true; }
        if (rr === 2) I.name = I.vert ? "wheel" : "swing";
        else if (I.vert) I.name = rr === 3 ? "seam" : (Math.abs(b.y - CY) > 100 ? "go" : "post");
        else if (I.back) I.name = I.kind === "mid" ? "comeback" : "curl";
        else if (I.inside) I.name = I.kind === "mid" ? "dig" : (dmax <= 4 ? "slant" : "in");
        else I.name = I.kind === "mid" ? "out" : (dmax <= 2 ? "flat" : "quick out");
        return I;
    }
    var COVN = { C0: "COVER 0", C1: "COVER 1", C2: "COVER 2", C3: "COVER 3", C4: "QUARTERS", M2: "2-MAN", T2: "TAMPA 2", PV: "PREVENT" };
    /* before the snap: the shell, the box and the corners' alignment */
    function preCov(L) { return L.prev ? "PV" : L.hi >= 2 ? "C2" : (L.hi === 1 ? (L.press ? "C1" : "C3") : "C0"); }
    /* after the snap: who's coming, who's bailing deep, are the corners carrying their men */
    function postRead() {
        var Q = qb(), rush = 0, deep = 0, man = 0, cbs = 0, deepLB = 0, maxD = 0;
        var tgt = of().filter(function (p) { var r = role(p); return r === 3 || r === 4; });
        df().forEach(function (p) {
            var d = depth(p), v = velOf(p), vx = v.x * dir();
            if (d > maxD) maxD = d;
            var tq = Q ? ((Q.x - p.x) * v.x + (Q.y - p.y) * v.y) / (hyp(Q.x - p.x, Q.y - p.y) || 1) : 0;
            if (role(p) === 6 ? (tq > 0.4 || d < 1) : (d < 1.2 || (d < 4 && tq > 1.4))) rush++;
            if ((d > 10 && vx > -0.8) || (d > 6 && vx > 1.6)) { deep++; if (role(p) === 7 && Math.abs(p.y - CY) < 70) deepLB++; }   // a safety rotating down isn't deep help
            if (role(p) === 8) {
                cbs++;
                var w = null, wd = 1e9; tgt.forEach(function (o) { var k = hyp(o.x - p.x, o.y - p.y); if (k < wd) { wd = k; w = o; } });
                if (w && wd < 60) { var vw = velOf(w); if (hyp(vw.x - v.x, vw.y - v.y) < 1.8) man++; }
            }
        });
        var isMan = cbs > 0 && man >= Math.min(2, cbs);
        var cov = deep >= 5 || (deep >= 4 && maxD > 19) ? "PV" : deep >= 4 ? "C4" : deep === 3 ? (deepLB && !isMan ? "T2" : "C3") : deep === 2 ? (isMan ? "M2" : "C2") : deep === 1 ? (isMan ? "C1" : "C3") : "C0";
        return { cov: cov, blitz: rush >= 5, rush: rush, man: isMan };
    }
    /* how well his route beats that coverage, in this down and distance */
    function routeValue(r, I, cov, blitz, quick) {
        var k = I.kind, v = 0, out = I.outside, ins = I.inside;
        switch (cov) {
            case "C2": v += k === "mid" && (out || I.back) ? 2.5 : 0; v += I.vert && I.name !== "go" ? 2 : 0; v += k === "mid" && ins ? 1.2 : 0; v += k === "short" && out ? -1 : 0; break;   // the hole by the sideline, the seam between the safeties
            case "C3": v += k === "short" ? 1.6 : 0; v += k === "mid" && (ins || I.back) ? 2 : 0; v += k === "mid" && out ? 1 : 0; v += I.vert ? -1.5 : 0; break;                           // flats, curls and seams under three deep
            case "C4": v += k === "short" ? 2 : 0; v += k === "mid" && ins ? 1 : 0; v += I.vert ? -2 : 0; break;                                                                           // four deep: take what's underneath
            case "C1": v += ins && k !== "deep" ? 1.8 : 0; v += k === "short" && ins ? 1 : 0; break;                                                                                         // man, one high: crossers and slants
            case "M2": v += ins ? 1.8 : 0; v += k === "mid" ? 1 : 0; v += I.vert ? -0.5 : 0; break;
            case "C0": v += k === "short" ? 3 : 0; v += ins ? 1 : 0; v += I.vert ? -1 : 0; break;                                                                                          // nobody deep: hit it fast
            case "T2": v += k === "mid" && (out || I.back) ? 2.6 : 0; v += k === "short" ? 1.2 : 0; v += I.vert && I.name !== "go" ? -2 : 0; break;                                       // the backer takes the seam: hit the sideline hole
            case "PV": v += k === "short" ? 2.5 : 0; v += k === "short" && out ? 0.8 : 0; v += k === "mid" ? 0.4 : 0; v += I.vert ? -3 : 0; break;                                          // take what's underneath, get out of bounds
        }
        if (cov === "C1" || cov === "M2" || cov === "C0") {           // man: go where he's the better player
            var dfn = null, dd = 1e9; df().forEach(function (p) { var k2 = hyp(p.x - r.x, p.y - r.y); if (role(p) >= 7 && k2 < dd) { dd = k2; dfn = p; } });
            var mis = (r.rbE ? rating(r.rbE) : 5) - (dfn && dfn.rbE ? rating(dfn.rbE) : 5);
            v += mis * 0.45;
            if (I.vert && mis >= 2 && cov !== "C0") v += 2;         // a burner on a slower corner: take the shot
        }
        if (blitz || quick) v += k === "short" ? 2.2 : (I.vert ? -2.5 : -0.5);
        var dn = +E.c._Oo, tg = +E.c._ky;
        if (dn >= 3) v += I.depth + (I.vert ? 6 : 1) >= tg ? 1.8 : -1.6;       // third down: past the sticks
        if (role(r) === 2) v -= blitz ? 0.3 : 1.4;                    // the back is the outlet
        return v;
    }
    /* the plan for this pass: quick game or not, and the order he'll look */
    function makePlan(cov, blitz, quick) {
        var R = of().filter(eligible).map(function (r) { var I = routeInfo(r); return { r: r, I: I, v: routeValue(r, I, cov, blitz, quick) }; });
        R.sort(function (a, b) { return b.v - a.v; });
        return { cov: cov, blitz: blitz, quick: quick, order: R.map(function (o) { return o.r.id; }), info: R };
    }
    function nameOf(p) { return p && p.rbE ? String(p.rbE[1] || "").charAt(0) + "." + p.rbE[2] : "his man"; }
    /* how far a pass goes (the engine's own flight: speed x0.986 and lift -0.08 a step; a bullet is 1.2x faster and half the arc) */
    /* endAu: the height it should be at when it gets there. A receiver can only catch it at 30 or lower,
       so passes are aimed to arrive about chest high (on its way down) rather than at his feet */
    var CHEST = 18;
    function flight(mt, au, bullet, endAu) {
        if (bullet) mt *= 1.2;
        endAu = endAu || 1;
        var ot = mt * 0.35 * (bullet ? 0.5 : 1), d = 0, n = 0; au = Math.max(+au || 1, 1.01);
        while ((ot > 0 || au > endAu) && au > 1 && n < 400) { mt *= 0.986; ot -= 0.08; d += mt; au += ot; n++; }
        return { d: d, n: n };
    }
    function powerFor(D, nt, au, bullet, endAu) {
        var lo = 20, hi = 100;
        for (var i = 0; i < 16; i++) { var mid = (lo + hi) / 2; if (flight(mid * nt, au, bullet, endAu).d < D) lo = mid; else hi = mid; }
        return (lo + hi) / 2;
    }
    function velOf(p) { return E.vel[p.id] || { x: 0, y: 0 }; }
    function eligible(p) { var r = role(p); return (r === 2 || r === 3 || r === 4) && +p._wu1 !== 4 && p.y > TOP - 10 && p.y < BOT + 10; }
    /* the engine turns a "throw" backwards into a QB run, so only aim forward of square */
    function forwardOk(dx, dy) { var a = Math.atan2(dy, dx) * 180 / Math.PI; return dir() > 0 ? Math.abs(a) < 95 : Math.abs(a) > 85; }
    /* where to throw to reach this receiver, and how open he'll be when it gets there (units; > 0 = open) */
    /* follow the throw frame by frame. While it's low enough to catch (30 or under), whoever gets a hand on it first has it:
       the receiver (on his route) or a defender (keeps going his way for a beat, then breaks on the ball) */
    function simThrow(B, tx, ty, nt, bullet, r) {
        var D = hyp(tx - B.x, ty - B.y) || 1, ux = (tx - B.x) / D, uy = (ty - B.y) / D;
        var Us = clamp(powerFor(D, nt, B._au1, bullet, CHEST), 22, 100);
        var mt = Us * nt * (bullet ? 1.2 : 1), ot = mt * 0.35 * (bullet ? 0.5 : 1), au = Math.max(+B._au1 || 1, 1.01), x = B.x, y = B.y;
        var vr = velOf(r), worst = 99, defs = [];
        df().forEach(function (p) { if (+p._wu1 !== 4 && !(+p._vv1 > 0)) defs.push({ p: p, v: velOf(p) }); });   // a blocked man can't make a play on it
        for (var i = 1; i < 300 && au > 1; i++) {
            mt *= 0.986; ot -= 0.08; x += ux * mt; y += uy * mt; au += ot;
            if (au > 30) continue;
            if (hyp(r.x + vr.x * i - x, r.y + vr.y * i - y) <= 16) return { safe: true, margin: worst, n: i };
            for (var k = 0; k < defs.length; k++) {
                var dk = defs[k], f = Math.min(i, 8);
                var m = hyp(dk.p.x + dk.v.x * f - x, dk.p.y + dk.v.y * f - y) - (16 + 3.3 * Math.max(0, i - 8));
                if (m < worst) worst = m;
                if (m <= 0) return { safe: false, margin: m, n: i, by: dk.p };
            }
        }
        return { safe: false, margin: worst, n: i };
    }
    function variant(r, bullet) {
        var B = ball(), Q = qb(), nt = Q && Q._nt1 || 0.1, v = velOf(r);
        var tx = r.x, ty = r.y, T = 36;                              // T: frames until it gets there
        for (var i = 0; i < 3; i++) {
            var D = hyp(tx - B.x, ty - B.y);
            T = flight(powerFor(D, nt, B._au1, bullet, CHEST) * nt, B._au1, bullet, CHEST).n + 3;
            tx = r.x + v.x * T; ty = r.y + v.y * T;
        }
        ty = clamp(ty, TOP + 10, BOT - 10);
        var deep = (tx - los()) * dir() / YD, D2 = hyp(tx - B.x, ty - B.y);
        if (D2 > flight(100 * nt, B._au1, bullet, CHEST).d * 0.96 || !forwardOk(tx - B.x, ty - B.y)) return { x: tx, y: ty, open: -999, deep: deep, T: T, bullet: bullet, r: r, safe: false };
        // separation when the ball gets there: each defender closes at about the receiver's own speed after a beat to react
        var vR = hyp(v.x, v.y), o = 999, near = 0;
        df().forEach(function (p) {
            if (+p._wu1 === 4) return;
            var vp = velOf(p), vD = clamp(Math.max(hyp(vp.x, vp.y), vR) * 0.95, 1.8, 4.8);
            var dd = hyp(p.x - tx, p.y - ty);
            var sep = dd - vD * Math.max(0, T - 12) - 12;
            if (sep < o) o = sep;
            if (dd < 70) near++;
        });
        if (near >= 2) o -= 10;                                       // two men around him: that's a pick waiting to happen
        var sim = simThrow(B, tx, ty, nt, bullet, r);
        return { x: tx, y: ty, open: o, deep: deep, T: T, bullet: bullet, r: r, safe: sim.safe, lane: sim.margin };
    }
    /* a bullet gets there first, a touch pass goes over the man underneath: take whichever one is safe */
    function passTo(r) {
        var B = ball(), D0 = hyp(r.x - B.x, r.y - B.y), blind = E.qb && E.qb.blind;
        var c = [variant(r, false)];
        if (D0 < 420) c.push(variant(r, true));
        c.forEach(function (o) { o.score = o.open + (o.safe || blind ? 0 : -160) + (o.bullet ? 5 : 0) + clamp(o.lane || 0, -10, 12) * 0.4; });
        c.sort(function (a, b) { return b.score - a.score; });
        var best = c[0]; best.open = best.score; return best;
    }
    function pressure() {
        var Q = qb(), best = 999;
        if (!Q) return { d: 999, p: 0 };
        df().forEach(function (p) { if (+p._vv1 > 0 || +p._wu1 === 4) return; var d = hyp(p.x - Q.x, p.y - Q.y); if (d < best) best = d; });
        return { d: best, p: clamp((75 - best) / 50, 0, 1) };
    }
    /* the finger: pulled back the opposite way from where he's looking; length = power */
    function setAim(x, y, Us) {
        var B = ball(); if (!B) return;
        var dx = x - B.x, dy = y - B.y, D = hyp(dx, dy) || 1;
        if (!forwardOk(dx, dy)) { dx = dir(); dy = 0; D = 1; }
        Us = clamp(Us, 22, 100);
        A.sx = 240 - dx / D * Us; A.sy = 135 - dy / D * Us; A.down = true;
    }
    function eyesOn(x, y) {                                        // keep aiming (the engine shows his aim line), not throwing
        var B = ball(), Q = qb(); if (!B || !Q) return;
        var D = hyp(x - B.x, y - B.y);
        setAim(x, y, powerFor(D, Q._nt1 || 0.1, B._au1, false) * 0.85);
    }
    /* a real QB isn't a laser: the miss grows with distance, pressure and a lower rating, and shrinks on harder difficulty */
    function gauss() { return (Math.random() + Math.random() + Math.random() + Math.random() - 2) * 1.73; }
    function aimMiss(o) {
        var B = ball(), q = E.qb || {}, skl = q.skl || 5, pr = pressure().p;
        var dl = E.dl === undefined ? 0.4 : E.dl, D = hyp(o.x - B.x, o.y - B.y);
        var sd = (3 + (10 - skl) * 1.1 + pr * 9) * (0.55 + D / 700) * (1.7 - 1.2 * dl);
        var ux = (o.x - B.x) / (D || 1), uy = (o.y - B.y) / (D || 1), side = gauss() * sd, along = gauss() * sd * 0.7;
        return { x: o.x - uy * side + ux * along, y: o.y + ux * side + uy * along, bullet: o.bullet, r: o.r, open: o.open, deep: o.deep, T: o.T };
    }
    function aimAt(o, exact) {                                     // set the throw, let go a moment later
        var B = ball(), Q = qb(), nt = Q && Q._nt1 || 0.1;
        if (!exact && o.r) o = aimMiss(o);
        var D = hyp(o.x - B.x, o.y - B.y) || 1;
        B._kt1 = !!o.bullet;
        setAim(o.x, o.y, powerFor(D, nt, B._au1, !!o.bullet, CHEST));
        E.qb.mode = "release"; E.qb.relT = now(); E.qb.target = o; E.qb.reaimed = false;
    }
    function throwAway() {
        var Q = qb(); if (!Q) return;
        aimAt({ x: Q.x + dir() * 240, y: Q.y < CY ? TOP - 80 : BOT + 80, bullet: false });
        say("throw away");
    }
    function qbAI() {
        var B = ball(), Q = qb(), q = E.qb;
        if (!B || !Q || !q) return;
        var t = (now() - E.snapT) / 1000, st = +B._qA;
        if (q.mode === "handoff") {
            // keep the finger on the back until the game takes the handoff (a fixed short tap could be missed on a slow frame)
            if (st === 19 || +B._J71 !== Q.id) { A.down = false; return; }
            var rbk = slots().RB;
            if (rbk) { A.wx = rbk.x; A.wy = rbk.y; }
            if (st === 1) { A.down = false; q.miss = (q.miss || 0) + 1; return; }      // the tap missed him: lift (back to the huddle-ready state), then tap again
            if (st === 2) { A.down = false; q.mode = "run"; try { _it1(B, B, true); } catch (x) { } say("handoff missed: QB keeps it"); return; }
            A.down = true;
            return;
        }
        if (q.mode === "release") {
            if (q.target && q.target.r && !q.reaimed && now() - q.relT > 20) {          // freshest lead right before letting go
                q.reaimed = true; var o2 = passTo(q.target.r); if (o2.open > -500) { var keep = q.relT; aimAt(o2); q.relT = keep; }
            }
            if (now() - q.relT > 50) { A.down = false; q.mode = "thrown"; say("throw"); }
            return;
        }
        if (q.mode === "thrown" || q.mode === "run") return;
        if (+B._J71 !== Q.id) return;
        // the snap: touch, then pull out of the dead zone so the play starts (routes, drop)
        if (st === 0) { A.down = true; A.sx = 240; A.sy = 135; return; }          // finger down where the touch started
        if (st === 1) { setAim(Q.x + dir() * 200, Q.y, 30); return; }              // ...then out of the dead zone: the snap
        if (st !== 2) return;
        var plan = q.plan;
        // after the snap: confirm the coverage, spot the blitz, change the plan if it's not what he expected
        if (!q.postDone && t >= q.recog && plan) {
            q.postDone = true;
            var pr0 = postRead(), lr = E.lastRead || {};
            if (q.sees) {
                if (pr0.cov !== plan.cov || pr0.blitz !== plan.blitz) {
                    var hot = pr0.blitz && !plan.quick;
                    q.plan = plan = makePlan(pr0.cov, pr0.blitz, plan.quick || pr0.blitz);
                    if (hot) { q.dropT = Math.min(q.dropT, t + 0.04); lr.hot = true; say("hot: blitz"); }
                    var f = plan.info[0]; if (f) lr.first = nameOf(f.r) + " (" + f.I.name + ")";
                }
                lr.saw = COVN[pr0.cov] + (pr0.blitz ? " BLITZ" : ""); lr.seen = E.fooled;
            } else { lr.fooled = true; q.trust = true; }             // he believed the disguise: he'll throw it where he expected it to be open
            lr.quick = plan.quick; q.readIdx = 0;
            say("read " + lr.saw + (lr.quick ? " quick" : "") + " first " + lr.first);
        }
        if (q.postDone && !q.post2 && q.sees && q.skl >= 7 && plan && t >= q.recog + 0.35) {
            q.post2 = true;
            var pr2 = postRead(), lr2 = E.lastRead || {};
            if ((pr2.cov === "T2" || pr2.cov === "PV") && pr2.cov !== plan.cov) {
                q.plan = plan = makePlan(pr2.cov, pr2.blitz, plan.quick);
                lr2.saw = COVN[pr2.cov]; var f2 = plan.info[0]; if (f2) lr2.first = nameOf(f2.r) + " (" + f2.I.name + ")";
                say("second look: " + lr2.saw);
            }
        }
        var fresh = !q.R || now() - q.lastEval >= 80;
        var R = fresh ? of().filter(eligible).map(passTo) : q.R.filter(function (o) { return eligible(o.r); });
        if (fresh) q.lastEval = now();
        if (!R.length) { eyesOn(Q.x + dir() * 200, Q.y); return; }
        if (plan) {                                                   // his progression, in the order he planned
            var pos = {}; plan.order.forEach(function (id, i) { pos[id] = i; });
            R.sort(function (a, b) { return (pos[a.r.id] === undefined ? 99 : pos[a.r.id]) - (pos[b.r.id] === undefined ? 99 : pos[b.r.id]); });
        } else {
            var want = E.off.intent === "deep" ? 15 : (E.off.intent === "quick" ? 4 : 9);
            R.sort(function (a, b) { return Math.abs(a.deep - want) - Math.abs(b.deep - want); });
        }
        q.R = R;
        var step = (plan && plan.quick ? 0.32 - q.skl * 0.01 : 0.5 - q.skl * 0.02) * (q.slow || 1);
        var tr = t - q.dropT, cur = R[Math.min(R.length - 1, Math.max(0, Math.floor(Math.max(0, tr) / step)))];
        // his eyes: a good QB looks the safety off first, then comes back to his first read
        if (t < q.dropT) {
            if (q.skl >= 7 && R.length > 1 && !(plan && plan.quick)) { var decoy = R[R.length - 1]; eyesOn(decoy.x, decoy.y); }
            else eyesOn(R[0].x, R[0].y);
            return;
        }
        eyesOn(cur.x, cur.y);
        if (!fresh) return;
        var pr = pressure();
        // open grass in front and his reads are covered: tuck it and run, like a player would
        if (tr > 0.9 && !q.ranCheck) {
            var lane = openLane(Q), spd0 = Q.rbE ? Q.rbE[4] : 5;
            if (lane > 7 && spd0 >= 5 && R.every(function (o) { return o.open < thrBase(q, pr, tr); }) && chance(0.15 + spd0 * 0.05)) {
                A.down = false; q.mode = "run"; try { _it1(B, B, true); } catch (x) { } say("scramble: open lane " + lane.toFixed(0) + " yd"); return;
            }
            if (tr > 1.6) q.ranCheck = true;
        }
        var thr = thrBase(q, pr, tr);
        if (plan && plan.quick) thr -= 8;                             // quick game: ball out on rhythm
        var readN = Math.min(R.length, 1 + Math.floor(Math.max(0, tr) / step));
        for (var i = 0; i < readN; i++) {
            var th = thr - (i === 0 && q.skl >= 7 ? 6 : 0) - (i === 0 && q.trust ? 22 : 0);   // a good QB throws his first read with anticipation; a fooled one trusts what he saw
            if (R[i].open > th) { aimAt(R[i]); say("throw read " + (i + 1) + " (" + role(R[i].r) + ") open " + Math.round(R[i].open)); return; }
        }
        var best = R.slice().sort(function (a, b) { return b.open - a.open; })[0];
        // nothing there: check it down once he's been through his reads
        if (readN >= R.length && tr > 1.2 && best.open > 2) { aimAt(best); say("checkdown open " + Math.round(best.open)); return; }
        // pressure: escape, get rid of it, never eat a drive-killing sack if he can help it
        if (pr.p > 0.7 && tr > 0.2) {
            var spd = Q.rbE ? Q.rbE[4] : 5;
            if (spd >= 6 && pr.d > 18 && chance(0.25 + spd * 0.05)) { A.down = false; q.mode = "run"; try { _it1(B, B, true); } catch (x) { } say("scramble"); return; }
            if (best.open > -6) { aimAt(best); say("throw under pressure " + Math.round(best.open)); return; }
            if (pr.p > 0.9 && chance(0.35 + q.skl * 0.06)) { throwAway(); return; }
        }
        if (tr > 2.8) { if (best.open > -4) { aimAt(best); say("late " + Math.round(best.open)); } else throwAway(); }
    }
    function thrBase(q, pr, tr) { return 26 + q.skl * 0.8 - pr.p * 18 - Math.min(18, tr * 7); }   // how open is open enough: shrinks as the play ages or the rush gets home
    /* how many yards of daylight are in front of him (nobody within reach of the lane) */
    function openLane(P) {
        var d = dir(), best = 0;
        [-50, 0, 50].forEach(function (oy) {
            var y = clamp(P.y + oy, TOP + 15, BOT - 15), free = 20;
            df().forEach(function (p) {
                if (+p._vv1 > 0 || +p._wu1 === 4) return;
                var ahead = (p.x - P.x) * d; if (ahead < -10) return;
                var lat = Math.abs(p.y - y), yd = Math.max(0, ahead) / YD;
                if (lat < 26 + ahead * 0.25) free = Math.min(free, yd);
            });
            best = Math.max(best, free);
        });
        return best;
    }
    /* the CPU ball carrier, played like you'd play him: juke (W/S) when a tackler closes, stutter (back) when one comes square,
       dive (forward) for the marker or the goal line. The engine reads a tap, not a hold, and each juke tires him a little */
    function runnerAI() {
        var B = ball(); if (!B) return;
        var car = byId(+B._J71);
        A.keys = {};                                                  // a tap lasts one frame
        if (!car || !car._K71 || role(car) === 1) return;             // the QB can't juke in this game: he just runs
        var d = dir(), t = now(), skl = car.rbE ? car.rbE[3] : 5, dl = E.dl === undefined ? 0.4 : E.dl;
        var H = +car._H71 || d, fwd = H > 0 ? 68 : 65, back = H > 0 ? 65 : 68;
        var th = null, td = 1e9, close = 0;
        df().forEach(function (p) {
            if (+p._vv1 > 0 || +p._wu1 === 4) return;
            var ahead = (p.x - car.x) * d; if (ahead < -12) return;
            var dd = hyp(p.x - car.x, p.y - car.y); if (dd < 30) close++;
            if (dd < td) { td = dd; th = p; }
        });
        if (t < (E.runCd || 0)) return;
        var toLine = ((+E.c._Wg1 || 0) - car.x) * d / YD, toGoal = ((d > 0 ? 2300 : 300) - car.x) * d / YD;
        // dive: for the sticks or the goal line, or when the tackle's coming anyway
        if (th && td < 26 && ((toLine > 0 && toLine < 2.2) || (toGoal > 0 && toGoal < 2.6) || close >= 2) && chance(0.45 + dl * 0.45)) {
            A.keys[fwd] = true; E.runCd = t + 1500; say("dive"); return;
        }
        // stutter: a man coming square at him, stop for a beat and let him fly by
        if (th && td < 34 && Math.abs(th.y - car.y) < 14 && (th.x - car.x) * d > 8 && chance(0.12 + 0.25 * dl)) {
            A.keys[back] = true; E.runCd = t + 900; say("stutter"); return;
        }
        // juke: side-step away from the closest tackler, if he still has some juke left
        E.jk = E.jk || {};
        var vt = velOf(th || car), vc = velOf(car), closing = th ? -(((th.x - car.x) * (vt.x - vc.x) + (th.y - car.y) * (vt.y - vc.y)) / (td || 1)) : 0;
        if (th && td < 42 && closing > 1 && (E.jk[car.id] || 0) < 3 && !(+car._HA1 < 1.0)) {   // a tackler closing in: two or three jukes a carry, like you'd do
            E.runCd = t + 300;
            if (chance((0.3 + skl * 0.05) * (0.6 + 0.6 * dl))) { E.jk[car.id] = (E.jk[car.id] || 0) + 1; A.keys[th.y > car.y ? 87 : 83] = true; E.runCd = t + 750; say("juke"); return; }
        }
        // the sideline: cut back in
        if (car.y < TOP + 22) { A.keys[83] = true; E.runCd = t + 400; } else if (car.y > BOT - 22) { A.keys[87] = true; E.runCd = t + 400; }
    }

    /* ======================================================================
       Every frame of a live play, and every player's move
       ====================================================================== */
    var lastF = 0;
    function frame() {
        var t = now(), dt = lastF ? Math.min(0.05, (t - lastF) / 1000) : 1 / 60;
        lastF = t;
        of().concat(df()).forEach(function (p) {                     // speeds per game frame (the ball flies in frames too), for leading receivers
            var pv = E.prev[p.id];
            if (pv) {                                                      // smoothed, and a snap into position isn't a sprint
                var v = E.vel[p.id] || { x: 0, y: 0 }, ix = p.x - pv.x, iy = p.y - pv.y, im = hyp(ix, iy);
                if (im > 6) { ix *= 6 / im; iy *= 6 / im; }
                v.x = v.x * 0.65 + ix * 0.35; v.y = v.y * 0.65 + iy * 0.35; E.vel[p.id] = v;
            }
            E.prev[p.id] = { x: p.x, y: p.y };
        });
        if (A.press > 0) A.press--;
        switch (E.phase) {
            case "call":
                if (E.auto) { E.call.play = E.forcePlay || E.coach || coachCall(); E.call.dis = DISG[(Math.random() * 4) | 0][0]; callDone(); }
                else if (watchOn() && now() - E.t0 > 500) { E.call.play = E.coach || coachCall(); E.call.dis = chance(0.25) ? DISG[1 + ((Math.random() * 3) | 0)][0] : "none"; callDone(); }
                break;
            case "aopre": if (now() - E.t0 > 700) doSnap(); break;
            case "pick":
                if (watchOn()) { if (now() - E.t0 > 650) doSnap(); break; }
                if (E.auto && E.userId < 0) pickUser(slots().MLB);
                if (E.userId > 0 && now() - E.pickT > 700) doSnap();
                else if (E.userId < 0 && now() - E.t0 > 12000) pickUser(slots().MLB);
                break;
            case "live":
                if (E.forceInt) {                                    // test switch: a defender sits on the landing spot
                    var Bf = ball();
                    if (Bf && +Bf._qA === 3) { try { var m = _Jm(E.c, E.c, 106), D = df().sort(function (a, b) { return hyp(a.x - m._j81, a.y - m._k81) - hyp(b.x - m._j81, b.y - m._k81); })[0]; if (D) { D.x = m._j81; D.y = m._k81; E.debug.forced = (E.debug.forced || 0) + 1; } } catch (x) { } }
                }
                if (E.on && E.c._Mo == E.c._No) { A.down = false; A.keys = {}; break; }     // turnover: the ball is yours
                if (E.ao && E.c._Mo != E.c._No) { A.down = false; A.keys = {}; break; }
                qbAI(); runnerAI();
                break;
        }
    }
    function steer(p) {
        var B = ball(); if (!B) return;
        var st = +B._qA;
        if (p.id === E.userId) { userSteer(p, st); return; }
        var dl = E.dl === undefined ? 0.4 : E.dl;
        if (p._K71) {                                                 // the CPU's backs and receivers: a step slower on the easier levels
            var rr = role(p); if (E.phase === "live" && rr >= 2 && rr <= 4 && +p._G71 > 0) p._G71 = +p._G71 * (0.9 + 0.1 * dl);
            return;
        }
        if (E.phase === "call" || E.phase === "pick") { p._G71 = 0; return; }
        if (E.phase !== "live") return;
        var a = E.assign[p.id];
        if (!a || !(st === 1 || st === 2 || st === 18 || (st === 19 && a.t === "rush"))) return;   // in the air / after the catch: the engine's pursuit
        var Q = qb(), d = dir(), by = +E.c._Xg1 || CY, tx = p.x, ty = p.y, sp = 1;
        switch (a.t) {
            case "rush": if (Q) { tx = Q.x; ty = Q.y; } break;
            case "contain": if (Q) { tx = Q.x + d * 12; ty = Q.y + a.side * 30; } break;
            case "spy": if (Q) { tx = los() + d * 6 * YD; ty = Q.y; sp = 0.8; } break;
            case "fill": { var rb = slots().RB; tx = los() - d * 10; ty = rb ? rb.y : by; } break;
            case "man": {
                var r = byId(a.who); if (!r) return;
                var v = velOf(r); tx = r.x + v.x * 9 - d * 8; ty = r.y + v.y * 9 + (by - r.y) * 0.05; break;          // a step ahead of his man (speeds are per frame)
            }
            case "zone": {
                var lx = los() + d * a.dx * YD, ly = a.y, R = a.deep ? 120 : 78, best = null, bs = -1e9;
                of().filter(eligible).forEach(function (r) {
                    var dd = hyp(r.x - lx, (r.y - ly) * 1.2); if (dd > R + 30) return;
                    var sc = -dd + depth(r) * (a.deep ? 9 : 2); if (sc > bs) { bs = sc; best = r; }
                });
                if (!best || (now() - E.snapT) < 230 + 260 * dl) { tx = lx; ty = ly; break; }          // your zone defenders see the route sooner on easier levels
                if (a.deep) { tx = los() + d * Math.max(a.dx, depth(best) + 4) * YD; ty = ly + (best.y - ly) * 0.65; }
                else {
                    tx = best.x - d * 10; ty = best.y + ((Q ? Q.y : by) - best.y) * 0.12;
                    var ox = tx - lx, oy = ty - ly, ol = hyp(ox, oy); if (ol > R) { tx = lx + ox / ol * R; ty = ly + oy / ol * R; }
                }
                break;
            }
        }
        var dist = hyp(tx - p.x, ty - p.y);
        if (dist < 3) { p._G71 = 0; return; }
        p._G71 = sp * clamp(dist / 14, 0.25, 1) * (1 - 0.07 * dl);   // and are a touch quicker to the spot
        p._I71 = _R71(p.x, p.y, tx, ty);
    }

    /* ======================================================================
       You
       ====================================================================== */
    var K = {}, PTR = { down: false, sx: 0, sy: 0, t0: 0, moveOk: false, cand: null, x0: 0, y0: 0 };
    function userSteer(p, st) {
        if (E.auto) return;
        if (st === 0 || E.phase !== "live") { p._G71 = 0; return; }
        var ix = (K.d || K.arrowright ? 1 : 0) - (K.a || K.arrowleft ? 1 : 0), iy = (K.s || K.arrowdown ? 1 : 0) - (K.w || K.arrowup ? 1 : 0);
        if (ix || iy) { p._G71 = 1; p._I71 = _R71(0, 0, ix, iy); return; }
        if (PTR.down && PTR.moveOk) {
            var w = toWorld(PTR.sx, PTR.sy), dd = hyp(w.x - p.x, w.y - p.y);
            if (dd > 5) { p._G71 = Math.min(1, dd / 18); p._I71 = _R71(p.x, p.y, w.x, w.y); return; }
        }
        p._G71 = 0;
    }
    function pickUser(p) {
        if (!p) return;
        E.userId = p.id;
        if (E.phase === "pick" && !E.pickT) { E.pickT = now(); uiHint(""); }
    }
    function userSwitch() {
        if (!E.on || E.phase !== "live") return;
        var B = ball(); if (!B) return;
        var best = null, bd = 1e9;
        df().forEach(function (p) { if (p.id === E.userId || +p._wu1 === 4) return; var d = hyp(p.x - B.x, p.y - B.y); if (d < bd) { bd = d; best = p; } });
        if (best) { E.userId = best.id; try { _AB(5, 1, false); } catch (x) { } }
    }
    function cam() { return _Vo._G52[0]; }
    function toWorld(cx, cy) {
        var cv = document.getElementById("canvas"), r = cv.getBoundingClientRect(), cm = cam();
        return { x: _T52(cm) + (cx - r.left) / r.width * _I52(cm), y: _V52(cm) + (cy - r.top) / r.height * _K52(cm) };
    }
    function nearDefender(w, maxd) {
        var best = null, bd = maxd;
        df().forEach(function (p) { var d = hyp(p.x - w.x, (p.y - 14) - w.y); if (d < bd) { bd = d; best = p; } });
        return best;
    }
    W.addEventListener("keydown", function (e) {
        if (!E.on || watchOn()) return;
        var k = (e.key || "").toLowerCase();
        var set = document.getElementById("rb-set");
        if (set && set.style.display === "flex") return;
        K[k] = true;
        if (E.phase === "call") {
            var ki = PKEYS.indexOf(k);
            if (ki >= 0 && DPLAYS[ki]) { E.call.play = DPLAYS[ki].k; uiCall(); }
            var mv = { arrowleft: -1, arrowright: 1, arrowup: -4, arrowdown: 4 }[k];
            if (mv) { var ci = 0; DPLAYS.forEach(function (p, i) { if (p.k === E.call.play) ci = i; }); E.call.play = DPLAYS[(ci + mv + DPLAYS.length) % DPLAYS.length].k; uiCall(); }
            if (k === "enter") callDone();
        } else if (E.phase === "pick") {
            if (k === "enter" || k === " ") { if (E.userId < 0) pickUser(slots().MLB); E.pickT = now() - 500; }
        } else if (E.phase === "live") {
            if (k === "e" || k === "q" || k === " ") userSwitch();
        }
        if (/^(w|a|s|d|e|q| |arrowup|arrowdown|arrowleft|arrowright)$/.test(k)) e.preventDefault();
    }, true);
    W.addEventListener("keyup", function (e) { K[(e.key || "").toLowerCase()] = false; }, true);
    W.addEventListener("blur", function () { K = {}; PTR.down = false; });
    W.addEventListener("pointerdown", function (e) {
        if (!E.on || watchOn() || (e.target.closest && e.target.closest("#rb-def .pc, #rb-set, #rb-hit"))) return;
        if (E.phase !== "pick" && E.phase !== "live") return;
        var w = toWorld(e.clientX, e.clientY);
        PTR.down = true; PTR.sx = e.clientX; PTR.sy = e.clientY; PTR.t0 = Date.now(); PTR.moveOk = true; PTR.x0 = e.clientX; PTR.y0 = e.clientY;
        if (E.phase === "pick") { var p = nearDefender(w, 30); if (p) { pickUser(p); try { _AB(5, 1, false); } catch (x) { } } PTR.moveOk = false; return; }
        var q = nearDefender(w, 16);
        PTR.cand = (q && q.id !== E.userId) ? q : null;                // a quick tap on a teammate switches to him
    }, true);
    W.addEventListener("pointermove", function (e) { if (PTR.down) { PTR.sx = e.clientX; PTR.sy = e.clientY; PTR.moveOk = true; } }, true);
    W.addEventListener("pointerup", function (e) {
        if (E.on && E.phase === "live" && PTR.down && PTR.cand && Date.now() - PTR.t0 < 230 && hyp(e.clientX - PTR.x0, e.clientY - PTR.y0) < 14) {
            E.userId = PTR.cand.id; try { _AB(5, 1, false); } catch (x) { }
        }
        PTR.down = false; PTR.cand = null;
    }, true);
    W.addEventListener("pointercancel", function () { PTR.down = false; }, true);

    /* ======================================================================
       The engine reads its inputs from the CPU's "player" during its drive
       ====================================================================== */
    function alive() {                                              // the match this drive belongs to is still running
        if (!E.on && !E.ao) return false;
        var L; try { L = _Qm(99); } catch (x) { L = null; }
        var c = L && L[0];
        if (c === E.c && (E.on ? c._Mo != c._No : c._Mo == c._No)) return true;
        if (E.ao) { E.ao = false; E.phase = ""; inputClear(); say("reset: auto offense"); return false; }
        E.on = false; E.phase = ""; E.userId = -4; inputClear(); uiHide();
        if (c === E.c) { try { c._uW = E.userDir; } catch (x) { } E.flipped = null; }
        say("reset: drive no longer live");
        return false;
    }
    function spoof() { return (E.on || E.ao) && E.c && E.c._qA == 2 && E.phase !== "" && alive(); }
    function inputClear() { A.down = false; A.press = 0; A.keys = {}; A.sx = 240; A.sy = 135; }
    var o__w = W.__w, o_zB = W._zB, o_GA1 = W._GA1, o_ts1 = W._ts1, o_vs1 = W._vs1, o_Kw = W._Kw, o_Nw = W._Nw, o_rt1 = W._rt1, o_st1 = W._st1;
    W.__w = function (b) { if (!spoof()) return o__w(b); b = +b; return b === 0 ? (A.down ? 0 : 1) : (b === 1 && A.down ? 1 : 0); };
    W._zB = function (b) { if (!spoof()) return o_zB(b); return +b === 1 && A.press > 0 ? 1 : 0; };
    W._GA1 = function (k) { if (!spoof()) return o_GA1(k); return A.keys[+k] ? 1 : 0; };
    W._ts1 = function (d) { if (!spoof()) return o_ts1(d); return A.sx; };
    W._vs1 = function (d) { if (!spoof()) return o_vs1(d); return A.sy; };
    if (typeof o_Kw === "function") W._Kw = function (a, b) { if (!spoof()) return o_Kw(a, b); return 0; };
    if (typeof o_Nw === "function") W._Nw = function (a, b) { if (!spoof()) return o_Nw(a, b); return 0; };
    if (typeof o_rt1 === "function") W._rt1 = function (a, b) { if (!spoof()) return o_rt1(a, b); return A.down ? 1 : 0; };
    if (typeof o_st1 === "function") W._st1 = function (a, b) { if (!spoof()) return o_st1(a, b); return A.press > 0 ? 1 : 0; };
    function installView() {                                         // the view's mouse position in the room
        try {
            var P = Object.getPrototypeOf(_Vo);
            if (!P || P.__rbDef) return;
            var oEs = P._Es1, oFs = P._Fs1;
            P._Es1 = function () { return spoof() ? A.wx : oEs.apply(this, arguments); };
            P._Fs1 = function () { return spoof() ? A.wy : oFs.apply(this, arguments); };
            P.__rbDef = true;
        } catch (x) { fail(x); }
    }

    /* ======================================================================
       Drawing: rings under your defenders, stars
       ====================================================================== */
    var CS = {};
    function cspr(key, w, h, paint) {
        if (CS[key] !== undefined) return CS[key];
        try { var cv = document.createElement("canvas"); cv.width = w; cv.height = h; paint(cv.getContext("2d"), w, h); return (CS[key] = rbSpriteFromCanvas(cv, "rbd_" + key)); }
        catch (x) { return (CS[key] = -1); }
    }
    function ring(col) {
        return cspr("ring" + col, 30, 14, function (c) {
            c.strokeStyle = col; c.lineWidth = 2.2; c.fillStyle = col.replace("rgb(", "rgba(").replace(")", ",0.22)");
            c.beginPath(); c.ellipse(15, 7, 13, 5.2, 0, 0, 6.2832); c.fill(); c.stroke();
        });
    }
    function drawRings(c) {
        if (!E.on || (E.phase !== "pick" && E.phase !== "live" && E.phase !== "call")) return;
        var rb = ring("rgb(56,132,255)"), rr = ring("rgb(255,52,52)");
        df().forEach(function (p) {
            if (p.id === E.userId) { if (rr >= 0) _9s(c, rr, 0, p.x, p.y + 1, 2, 2, 0, 16777215, 0.75 + 0.25 * Math.sin(Date.now() / 120)); }
            else if (E.phase === "pick" && rb >= 0) _9s(c, rb, 0, p.x, p.y + 1, 2, 2, 0, 16777215, 0.9);
        });
    }
    /* red stars: the CPU's star defenders while you have the ball */
    var STAR = { key: "", ids: {} };
    function cpuDfStar(c, dm) {
        var uid = teamUid(c, c._No ? 0 : 1), key = uid + ":" + c._aE1;
        if (STAR.key !== key) { STAR.key = key; STAR.ids = {}; }
        if (STAR.ids[dm.id] === undefined) {
            var same = insts(103).filter(function (p) { return p._4r == dm._4r; }).sort(function (a, b) { return a.y - b.y; });
            var ros = pickPos((W.RB_ROSTERS && RB_ROSTERS[String(uid)]) || [], +dm._4r, same.length);
            for (var j = 0; j < same.length; j++) STAR.ids[same[j].id] = rating(ros[j]) >= 9;
            if (STAR.ids[dm.id] === undefined) STAR.ids[dm.id] = false;
        }
        return STAR.ids[dm.id];
    }
    function starFor(dm) {
        var r = +dm._4r;
        if (E.on) return dm.rbStar ? (r >= 6 ? 255 : 65535) : 0;      // yours on defense: red, theirs on offense: yellow
        if (r >= 6 && r <= 9 && dm._lk2 !== undefined) { var c = _Qm(99)[0]; return c && cpuDfStar(c, dm) ? 255 : 0; }
        return 0;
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
            "#rb-def .bn{position:absolute;left:50%;top:6px;transform:translateX(-50%) skewX(-10deg);min-width:260px;padding:8px 28px 9px;text-align:center;" +
            "background:linear-gradient(180deg,rgba(13,20,38,.92),rgba(6,10,20,.92));border-left:4px solid #e1263c;box-shadow:0 10px 28px rgba(0,0,0,.5);opacity:0;transition:opacity .2s}" +
            "#rb-def .bn.on{opacity:1}#rb-def .bn b{display:block;font-family:" + F + ";font-weight:normal;font-size:26px;letter-spacing:1px;transform:skewX(10deg)}" +
            "#rb-def .bn i{display:block;font-style:normal;font-size:13px;letter-spacing:3px;color:#c9d3e6;transform:skewX(10deg)}" +
            "#rb-def .hint{position:absolute;left:50%;bottom:74px;transform:translateX(-50%);padding:7px 18px;font-size:14px;letter-spacing:2.5px;background:rgba(5,9,18,.82);" +
            "border:1px solid rgba(255,255,255,.18);white-space:nowrap;opacity:0;transition:opacity .2s}#rb-def .hint.on{opacity:1}" +
            "#rb-def .hint em{font-style:normal;color:#ff6b6b}#rb-def .hint u{text-decoration:none;color:#6fb0ff}" +
            "#rb-def .pc{position:absolute;left:24px;right:24px;bottom:122px;height:318px;pointer-events:auto;background:linear-gradient(170deg,rgba(17,26,46,.95),rgba(7,11,22,.96) 70%);" +
            "border:1px solid rgba(255,255,255,.14);box-shadow:0 20px 50px rgba(0,0,0,.6);transform:translateY(470px);opacity:0;transition:transform .28s cubic-bezier(.2,.8,.2,1),opacity .2s}" +
            "#rb-def .pc.on{transform:none;opacity:1}#rb-def .pc::before{content:'';position:absolute;left:0;top:0;right:0;height:4px;background:linear-gradient(90deg,#1f5bff,#e1263c,#e9a40c)}" +
            "#rb-def .hd{position:absolute;left:20px;right:20px;top:14px;height:30px;display:flex;align-items:center;gap:12px}" +
            "#rb-def .hd .tag{padding:3px 12px;font-size:12px;letter-spacing:3px;background:#e1263c;transform:skewX(-12deg)}#rb-def .hd .tag i{display:inline-block;font-style:normal;transform:skewX(12deg)}" +
            "#rb-def .hd b{font-family:" + F + ";font-weight:normal;font-size:22px;letter-spacing:.5px}" +
            "#rb-def .hd span{font-size:14px;letter-spacing:2px;color:#aebbd3}" +
            "#rb-def .hd .sim{margin-left:auto;pointer-events:auto;font-family:" + C + ";font-size:12px;letter-spacing:2px;color:#c6cfdd;background:transparent;border:1px solid rgba(255,255,255,.3);padding:5px 12px;cursor:pointer}" +
            "#rb-def .hd .sim:hover{border-color:#fff;color:#fff}" +
            "#rb-def .grid{position:absolute;left:20px;right:20px;top:52px;display:grid;grid-template-columns:repeat(4,1fr);gap:6px 8px}" +
            "#rb-def .card{box-sizing:border-box;height:52px;padding:6px 10px;background:rgba(255,255,255,.06);border:1px solid rgba(255,255,255,.08);cursor:pointer;position:relative;overflow:hidden;transition:background .12s}" +
            "#rb-def .card:hover{background:rgba(255,255,255,.12)}#rb-def .card.on{background:#fff;color:#0a0f1a;border-color:#fff}" +
            "#rb-def .card b{display:block;font-family:" + F + ";font-weight:normal;font-size:15px;letter-spacing:.4px}" +
            "#rb-def .card small{display:block;font-size:11px;line-height:1.25;color:#9aa6bd;margin-top:3px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;padding-right:14px}#rb-def .card.on small{color:#3b4458}" +
            "#rb-def .card .ky{position:absolute;right:8px;bottom:5px;font-style:normal;font-size:10px;color:#6f7b93}#rb-def .card.on .ky{color:#556}" +
            "#rb-def .card .co{position:absolute;right:64px;top:6px;text-decoration:none;font-size:10px;letter-spacing:2px;padding:1px 6px;background:#e9a40c;color:#111}" +
            "#rb-def .card em{position:absolute;right:8px;top:7px;font-style:normal;font-size:10px;letter-spacing:2px;padding:1px 6px;background:#1f5bff;color:#fff}" +
            "#rb-def .card em.BLITZ{background:#e1263c}#rb-def .card em.MAN{background:#7a3cff}#rb-def .card em.RUN{background:#e9a40c;color:#111}#rb-def .card em.DEEP{background:#12a38b}" +
            "#rb-def .rows{position:absolute;left:20px;right:220px;top:230px;display:grid;grid-template-columns:1fr 1fr;gap:6px 18px}" +
            "#rb-def .row{display:flex;align-items:center;gap:10px}#rb-def .row label{width:84px;flex:none;font-size:12px;letter-spacing:2px;color:#aebbd3}" +
            "#rb-def .seg{display:flex;gap:4px;flex:1}#rb-def .seg button{flex:1;height:26px;border:0;padding:0 3px;cursor:pointer;font-family:" + C + ";font-size:12px;letter-spacing:1px;color:#c6cfdd;background:rgba(255,255,255,.07);transform:skewX(-10deg)}" +
            "#rb-def .seg button span{display:inline-block;transform:skewX(10deg);white-space:nowrap}#rb-def .seg button:hover{background:rgba(255,255,255,.16);color:#fff}" +
            "#rb-def .seg button.on{background:#fff;color:#0a0f1a}" +
            "#rb-def .go{position:absolute;right:20px;bottom:16px;width:180px;height:68px;font-family:" + F + ";font-size:24px;color:#0a0f1a;background:#fff;border:0;cursor:pointer;transform:skewX(-10deg);box-shadow:0 6px 18px rgba(0,0,0,.45)}" +
            "#rb-def .go i{display:inline-block;font-style:normal;transform:skewX(10deg)}#rb-def .go small{display:block;font-family:" + C + ";font-size:11px;letter-spacing:2px;color:#556}" +
            "#rb-def .go:hover{filter:brightness(1.08)}" +
            "#rb-def .lr{position:absolute;left:0;top:-30px;height:24px;max-width:100%;display:flex;align-items:center;gap:6px;padding:0 12px;font-size:12px;letter-spacing:1.5px;color:#c9d3e6;" +
            "background:rgba(6,10,20,.9);border:1px solid rgba(255,255,255,.14);white-space:nowrap;overflow:hidden}" +
            "#rb-def .lr em{font-style:normal;font-size:10px;letter-spacing:2px;padding:1px 6px;background:#1f5bff;color:#fff}#rb-def .lr b{font-weight:normal;color:#fff}" +
            "#rb-def .lr i{font-style:normal}#rb-def .lr i.y{color:#7dff9b}#rb-def .lr i.n{color:#ff8a8a}";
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
            var t = e.target.closest("[data-k]"); if (!t || !E.on) return;
            var k = t.getAttribute("data-k"), v = t.getAttribute("data-v");
            if (k === "play") E.call.play = v;
            else if (k === "dis") E.call.dis = v;
            else if (k === "sim") { simRest(); return; }
            else if (k === "go") { callDone(); return; }
            else E.call.adj[k] = v === "true" ? true : (v === "false" ? false : v);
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
        return (sp < 0 ? E.offName : E.defName).toUpperCase().slice(0, 12) + " " + y;
    }
    function uiCall() {
        ui();
        if (watchOn()) { try { showLook(); } catch (x) { fail(x); } return; }   // CPU vs CPU: the coach calls it, nothing to show
        var call = E.call, h = "";
        var dd = ordinal(E.down) + " & " + (E.spot + E.togo >= 50 ? "GOAL" : E.togo);
        h += '<div class="hd"><div class="tag"><i>DEFENSE</i></div><b>' + dd + '</b><span>' + spotText(E.spot) + " · " + E.offName.toUpperCase() + " BALL</span>" +
             '<button class="sim" data-k="sim">SIM REST OF DRIVE</button></div>';
        var lr = E.lastRead;
        if (lr && lr.saw) {
            h += '<div class="lr"><em>LAST PLAY</em> ' + lr.qb.toUpperCase() + " READ <b>" + lr.saw + "</b>" + (lr.hot ? " · <b>HOT ROUTE</b>" : (lr.quick ? " · QUICK GAME" : "")) +
                 (lr.first ? " · FIRST LOOK " + lr.first.toUpperCase() : "") + (lr.fooled ? ' · <i class="y">YOUR DISGUISE FOOLED HIM</i>' : (lr.seen ? ' · <i class="n">HE SAW THROUGH THE DISGUISE</i>' : "")) + "</div>";
        }
        h += '<div class="grid">';
        DPLAYS.forEach(function (p, i) {
            h += '<div class="card' + (call.play === p.k ? " on" : "") + '" data-k="play" data-v="' + p.k + '"><em class="' + p.t + '">' + p.t + "</em>" + (E.coach === p.k ? '<u class="co">COACH</u>' : "") +
                 "<b>" + p.n + "</b><small>" + p.d + '</small><i class="ky">' + PKEYS[i] + "</i></div>";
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
        try { showLook(); } catch (x) { fail(x); }
    }
    function callDone() {
        if (!E.on || E.phase !== "call") return;
        try { _AB(5, 1, false); } catch (x) { }
        if (UI) UI.pc.classList.remove("on");
        try { showLook(); } catch (x) { fail(x); }
        E.phase = "pick"; E.t0 = now(); E.pickT = 0; E.userId = -4;
        if (watchOn()) return;
        var touch = W.matchMedia && W.matchMedia("(pointer: coarse)").matches;
        uiHint(touch ? "TAP A <u>DEFENDER</u> TO CONTROL HIM · HE TURNS <em>RED</em>"
                     : "CLICK A <u>DEFENDER</u> TO CONTROL HIM · <em>WASD</em> MOVE · <em>E</em> SWITCH");
    }
    function uiHide() { if (!UI) return; UI.pc.classList.remove("on"); UI.hint.classList.remove("on"); }

    /* ======================================================================
       Hooks
       ====================================================================== */
    var o1E1 = W._1E1, ov11 = W._v11, opG1 = W._pG1, oqA1 = W._qA1, osb2 = W._sb2, o7g1 = W._7g1;
    W._1E1 = function (dm, em) {
        if (E.on && dm !== E.c) alive();                                       // a different match: forget the old drive
        if (E.on && dm === E.c && dm._qA != 2) engStop("drive flow");          // score, quarter, punt...: your direction back
        if (E.ao && dm === E.c && dm._qA != 2) aoEnd("drive flow");
        if (!E.on && E.flipped) unflip();
        if (!E.on && dm && dm._3C == 3 && dm._Mo != dm._No && dm._aE1 !== E.simDrive && enabled(dm)) {
            try { if (engStart(dm)) return; } catch (err) { fail(err); E.on = false; unflip(); uiHide(); }
        }
        if (watchOn() && dm && dm._3C == 1) {                                  // CPU vs CPU: kickoffs are simulated (nobody to return one)
            var gk = _Jm(dm, em, 92), sok = gk._so; gk._so = true;
            try { return o1E1(dm, em); } finally { gk._so = sok; }
        }
        return o1E1(dm, em);
    };
    W._v11 = function (dm, em, mm) {
        if (E.on && dm !== E.c) alive();
        if (!E.on && E.flipped) unflip();
        if (dm && dm._Mo == dm._No && watchOn() && +dm._Oo >= 1 && +dm._Oo <= 4) {   // CPU vs CPU: your side's offense is the AI too
            if (E.on) engStop("your side's ball");
            try { aoBegin(dm); } catch (err) { fail(err); E.ao = false; return ov11(dm, em, mm); }
            if (+dm._Oo !== 4 && clockKick()) { aoEnd("clock: fg"); dm._qA = 1; dm._3C = 6; o1E1(dm, dm); return; }
            if (+dm._Oo === 4) { var d4 = fourthDown(); if (d4 !== "go") { aoEnd("4th down: " + d4); dm._qA = 1; dm._3C = d4 === "fg" ? 6 : 5; o1E1(dm, dm); return; } }
            ov11(dm, em, true);
            if (E.ao && insts(105).length) { try { aoSetup(); } catch (err) { fail(err); aoEnd("setup failed"); } }
            return;
        }
        if (!E.on || dm !== E.c) return ov11(dm, em, mm);
        var c = dm;
        if (c._Mo == c._No) { engStop("your ball"); return ov11(dm, em, mm); }
        if (+c._Oo !== 4 && +c._Oo < 5 && clockKick()) { engStop("clock: fg"); c._qA = 1; c._3C = 6; o1E1(c, c); uiBanner("FIELD GOAL", "TIME'S RUNNING OUT", 1.4); return; }
        if (+c._Oo === 4) {
            var dec = fourthDown();
            if (dec !== "go") { engStop("4th down: " + dec); c._qA = 1; c._3C = dec === "fg" ? 6 : 5; o1E1(c, c); return; }
            uiBanner("4TH DOWN", E.offName.toUpperCase() + " IS GOING FOR IT", 1.4);
        }
        var g = E.g, of1 = g._of1;
        g._of1 = of1 ? 0 : 1;                                        // their colours on the offense, yours on defense
        try { ov11(dm, em, true); } finally { g._of1 = of1; }
        if (E.on && insts(105).length) { try { setupPlay(); } catch (err) { fail(err); try { simRest(); } catch (x) { unflip(); } } }   // can't set the play up: simulate the rest of the drive rather than get stuck
    };
    W._pG1 = function (dm, em) {
        if ((E.on || E.ao) && dm === E.c) { try { frame(); } catch (err) { fail(err); } }
        return opG1(dm, em);
    };
    W._qA1 = function (dm, em) {
        var r = oqA1(dm, em);
        if (E.on && dm && dm._4r !== undefined) { try { steer(dm); } catch (err) { fail(err); } }
        return r;
    };
    W._sb2 = function (dm, em) {
        osb2(dm, em);
        try { drawRings(dm); } catch (err) { fail(err); }
    };
    W._7g1 = function (dm, em) {
        if (dm && dm._4r !== undefined && dm.id !== undefined) {
            try {
                var col = starFor(dm);
                if (col) {
                    var B = null; try { B = _Jm(dm, em, global._Rw); } catch (x) { }
                    if (B && (B._qA == 0 || B._qA == 1 || B._qA == 2)) {
                        var a = (Math.sin(Date.now() / 200) + 1) / 2;
                        _9s(dm, 75, 0, dm.x, dm.y - (+dm._mk2 || 0) - (+dm._Ts || 0) - 6, dm._bn, dm._cn, 0, col, a);
                    }
                }
            } catch (x) { }
        }
        return o7g1(dm, em);
    };
    /* a CPU touchdown in a live play: no "PAT or 2?" box for you; the game kicks its PAT the simulated way */
    var oqY = W._qY;
    if (typeof oqY === "function") W._qY = function (dm, em, mm) {
        var w = watchOn();
        if (!w && (!E.on || !E.g || E.c._Mo == E.c._No)) return oqY(dm, em, mm);
        var g = E.g || _Jm(dm, em, 92), so = g._so;                   // the extra point is simulated (CPU vs CPU: for both sides)
        g._so = true;
        try { return oqY(dm, em, mm); } finally { g._so = so; say("play over: code " + mm); }
    };
    /* the CPU's catches and touchdowns aren't yours: no achievements during its drives */
    var o__B = W.__B;
    if (typeof o__B === "function") W.__B = function (dm, em, id) { if (watchOn() || (E.on && E.c && E.c._Mo != E.c._No)) return; return o__B(dm, em, id); };
    /* while the CPU has the ball: no route lines (that would give its play away) and no QB stat box */
    var obL1 = W._bL1, oxK1 = W._xK1, osS1 = W._sS1;
    if (typeof osS1 === "function") W._sS1 = function (dm, em) { if ((E.on && dm && dm._K71) || E.ao) return; return osS1(dm, em); };   // their QB/handoff circles
    if (typeof obL1 === "function") W._bL1 = function (dm, em) { if (E.on || E.ao || watchOn()) return; return obL1(dm, em); };
    /* the HUD (scorebug, kick tag, ball carrier's name) stays up on defense: the CPU's players are real now */
    E._coach = function () { return { call: coachCall(), prevent: needPrevent(), s: gameState() }; };
    E._route = function () { return of().filter(eligible).map(function (r) { var P = routeOf(r); return { role: role(r), at: [Math.round(r.x), Math.round(r.y)], o: [r._4z1, r._5z1], Zs: r._Zs1, J: r._Jz1, pts: P && P.map(function (p) { return [Math.round((p.x - los()) * dir() / YD), Math.round(p.y)]; }) }; }); };
    E._dbg = function () { try { return { R: of().filter(eligible).map(function (r) { var o = passTo(r); return { role: role(r), open: Math.round(o.open), deep: Math.round(o.deep), T: +o.T.toFixed(2), bullet: o.bullet, x: Math.round(o.x), y: Math.round(o.y), rx: Math.round(r.x), ry: Math.round(r.y) }; }), pr: pressure(), dir: dir(), los: los() }; } catch (x) { return { err: String(x) }; } };
    var WT = { pop: 0, idle: 0 };
    setInterval(function () {
        if (!watchOn()) { WT.pop = WT.idle = 0; return; }
        try {
            var c = insts(99)[0]; if (!c) return;
            var t = now();
            if (insts(73).length) {                                   // a pop-up waiting for a tap: press its first button
                if (!WT.pop) WT.pop = t;
                else if (t - WT.pop > 1400) {
                    var B2 = insts(29).concat(insts(36)).filter(function (b) { return b._9n !== undefined && b._9n !== -4 && b._Vm; }).sort(function (a, b) { return a.x - b.x; })[0];
                    if (B2) { WT.pop = 0; say("watch: continue"); _Vc2(B2._9n)(B2, B2); }
                }
            } else WT.pop = 0;
            // between plays the game moves on by itself; only a screen that's waiting for a tap (end of a quarter,
            // halftime...) gets a nudge, once nothing has changed for a while
            var key = c._qA + "|" + c._3C + "|" + c._mE1;
            if (+c._qA === 1 && !E.noNudge) {
                if (key !== WT.key) { WT.key = key; WT.idle = t; }
                else if (t - WT.idle > (+c._3C === 13 || +c._3C === 0 ? 2500 : 6000)) { WT.idle = t; say("watch: nudge at stage " + c._3C); _yJ1(c, c); _1E1(c, c); }
            } else { WT.key = key; WT.idle = t; }
        } catch (err) { fail(err); }
    }, 300);
    console.log("[RB mod] playable defense (engine) ready");
})();
