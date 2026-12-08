/* Real rosters (Madden NFL 27 ratings converted to Retro Bowl 1-10 stats).
   Loaded before RetroBowl.js. Entry: [position, first, last, skill, speed, strength, stamina]
   Positions: 1 QB, 2 RB, 3 TE, 4 WR, 5 OL, 6 DL, 7 LB, 8 CB, 9 S, 10 K */
var RB_MAX_ROSTER = 24;
var RB_SALARY_SCALE = 0.286;
var RB_ROSTERS = {"0": [[1, "Josh", "Allen", 10, 7, 10, 10], [2, "James", "Cook", 5, 9, 6, 7], [4, "DJ", "Moore", 7, 8, 5, 6], [4, "Khalil", "Shakir", 7, 8, 4, 5], [4, "Keon", "Coleman", 5, 7, 5, 4], [3, "Dalton", "Kincaid", 6, 6, 5, 6], [5, "Dion", "Dawkins", 9, 4, 9, 8], [5, "Austin", "Corbett", 6, 3, 7, 4], [5, "Connor", "McGovern", 8, 3, 8, 6], [5, "O'Cyrus", "Torrence", 6, 2, 8, 6], [5, "Spencer", "Brown", 8, 4, 8, 6], [6, "Greg", "Rousseau", 9, 5, 9, 8], [6, "Bradley", "Chubb", 7, 4, 8, 5], [6, "Ed", "Oliver", 7, 4, 8, 6], [6, "Deone", "Walker", 7, 2, 7, 4], [7, "Terrel", "Bernard", 6, 5, 5, 6], [7, "Dorian", "Williams", 4, 5, 4, 5], [7, "Kaleb", "Elarms-Orr", 4, 5, 4, 3], [8, "Christian", "Benford", 5, 6, 4, 6], [8, "Davison", "Igbinosun", 4, 6, 4, 5], [9, "Cole", "Bishop", 5, 6, 4, 6], [9, "Amani", "Hooker", 6, 6, 4, 6], [10, "Tyler", "Bass", 5, 6, 5, 4]]};

function rbApplyRealRoster(team, dm, em) {
    try {
        if (team._to) { console.log("[RB mod] college mode, keeping generated roster"); return false; }
        if (!(team._Er >= 0)) return false;          // team not chosen yet
        var list = RB_ROSTERS[String(team._Er)];
        if (!list) { console.log("[RB mod] no real roster for team id " + team._Er); return false; }
        _Ny(team._sp);
        team._sp = _By();
        for (var i = 0; i < list.length; i++) {
            var e = list[i];
            var p = _X41(team, dm, e[0], 0, 2, 4);
            _yn(p, "fname", e[1]);
            _yn(p, "lname", e[2]);
            var stats = ["skill", "speed", "strength", "stamina"];
            for (var k = 0; k < 4; k++) {
                _yn(p, stats[k], e[3 + k]);
                _yn(p, "max_" + stats[k], Math.min(10, e[3 + k] + 1));
            }
            _yn(p, "salary", _781(team, dm, p));
            _yn(p, "signed_year", -1);
            _yn(p, "teamid", team._Er);
            _Or(team._sp, p);
        }
        console.log("[RB mod] real roster loaded for team " + team._Er + ": " + list.length + " players");
        return true;
    } catch (err) {
        console.log("[RB mod] roster load failed: " + err);
        return false;
    }
}

/* Roster screen: big rosters don't fit, so show offense (+K) and defense on two pages
   with an arrow button above the helmet button to flip between them. */
var RB_ROSTER_PAGE = 0;          // 0 = offense + kicker, 1 = defense
var RB_ROSTER_CTX = null;

function rbRosterScreenInit(dm, em) {
    try {
        var cards = dm._Yj1;
        if (!cards || cards.length <= 12) return;   // small rosters keep the normal layout
        RB_ROSTER_CTX = { dm: dm, em: em };
        var id = _8n(8, 152, "Instances", 31);      // same button type as home / helmet
        _Jm(dm, em, id)._9n = rbToggleRosterPage;
        RB_ROSTER_CTX.btn = id;
        rbLayoutRosterPage();
    } catch (err) {
        console.log("[RB mod] roster screen init failed: " + err);
    }
}

function rbToggleRosterPage() {
    RB_ROSTER_PAGE = 1 - RB_ROSTER_PAGE;
    rbLayoutRosterPage();
}

function rbLayoutRosterPage() {
    try {
        var ctx = RB_ROSTER_CTX;
        if (!ctx) return;
        var dm = ctx.dm, em = ctx.em, cards = dm._Yj1;
        var vis = [], hid = [];
        for (var i = 0; i < cards.length; i++) {
            var c = _Jm(dm, em, cards[i]);
            if (!c || c._4q === undefined) continue;
            var pos = _5n(c._4q, "position");
            var def = (pos >= 6 && pos <= 9);
            ((RB_ROSTER_PAGE === 1) === def ? vis : hid).push(c);
        }
        var perRow = 6;
        var r = (vis.length ? vis[0]._Rs : 80) + 4;
        var h = vis.length ? vis[0]._Ts : 80;
        var rows = Math.max(1, Math.ceil(vis.length / perRow));
        var cy = Math.round(270 * 0.49) - 44 * (rows - 1);
        for (var k = 0; k < vis.length; k++) {
            var row = Math.floor(k / perRow), col = k % perRow;
            var n = Math.min(perRow, vis.length - row * perRow);
            var startX = 240 + 10 - (n - 1) * r * 0.5;
            vis[k].x = startX + col * r - r * 0.5;
            vis[k].y = cy + row * 88 - h * 0.5;
        }
        for (var j = 0; j < hid.length; j++) hid[j].x = -4000;
        var hdr = _Jm(dm, em, 100488);
        if (hdr && typeof hdr._Vm === "string") {
            hdr._Vm = (RB_ROSTER_PAGE ? "DEFENSE" : "OFFENSE") + " - " + hdr._Vm.replace(/^(OFFENSE|DEFENSE) - /, "");
        }
        var b = _Jm(dm, em, ctx.btn);
        if (b) b._QI = RB_ROSTER_PAGE ? 129 : 55;   // arrow down -> defense, arrow up -> offense
    } catch (err) {
        console.log("[RB mod] roster page layout failed: " + err);
    }
}
