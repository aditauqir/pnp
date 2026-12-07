// ============================================================================
// Paper 2 — M4 probe: OTM2 crossing-sequence simulator
//
// "Adi (Noor Tauqir)" — AGPLv3.
//
// Independent oracle for paper2/M2B.lean's machines + machinery:
//   * OTM2.tick  (M1B.lean L45-52): delta = (newCtrl, dirCode, writeBit);
//     dirCode 0 -> head-1 (Nat truncation), 1 -> head+1, _ -> head;
//     reads tape[head], writes writeBit at head only.
//   * palTape    (M2B.lean L1245-1250): k < m -> testBit x k (LSB first);
//     k < 3m -> true; k < 4m -> testBit x (4m-1-k); else false.
//   * splice     (M2B.lean L325-326): k <= bnd -> f k, else g k.
//   * crossStep/crossData (M2B.lean L160-172): (arrival ctrl, direction)
//     pairs for boundary crossings within a horizon.
//   * AcceptsAt2 (M2B.lean L685+): ctrl = 1 at tf, no IsHalt {1,2} before.
//   * mm1Delta   (M2B.lean L1401-1412), mm2Step/mm2Delta (L1645-1669).
//
// Checks (all assertions):
//   1. mm1 (Q=11, m=1, T=5): members 0110/1111 accept at t=5 (no earlier
//      halt); splices 0111/1110 hit ctrl 2 at t=4 and stay (absorbing).
//   2. mm2 (Q=35, m=2, T=8): 4 members accept at t=8; 12 splices first hit
//      ctrl 2 at t <= 8, never ctrl 1 through t=12.
//   3. Crossing sequences at bnd = 2m = 4: single pairs (1-pass) and
//      injective on x (4 distinct >= 2^m) — the pigeonhole at witness scale.
//   4. A3 mirror demo: pair (x* = 2^{m-1}, y = 0): member/splice agree on
//      cells 0..3m-1, first differ at 3m; configs 0..6 identical; divergence
//      = first read of cell 3m; member accepts at 8 >= 3m = 6.
//   5. palTape palindrome property (m=1..3, all x) + 16 distinct tapes.
// ============================================================================

use std::collections::HashSet;

const TL: usize = 64; // head never exceeds ~10; 64 is ample
type Tape = [bool; TL];
type Delta = fn(u32, bool) -> (u32, u32, bool);

#[derive(Clone, Copy, PartialEq, Debug)]
struct Cfg {
    ctrl: u32,
    head: usize,
    tape: Tape,
}

fn is_halt(c: u32) -> bool {
    c == 1 || c == 2
}

fn pal_tape(m: usize, x: u32) -> Tape {
    let mut t = [false; TL];
    for k in 0..TL {
        t[k] = if k < m {
            (x >> k) & 1 == 1
        } else if k < 3 * m {
            true
        } else if k < 4 * m {
            (x >> (4 * m - 1 - k)) & 1 == 1
        } else {
            false
        };
    }
    t
}

fn splice(f: &Tape, g: &Tape, bnd: usize) -> Tape {
    let mut t = *f;
    for k in (bnd + 1)..TL {
        t[k] = g[k];
    }
    t
}

/// OTM2.tick: read tape[head], delta = (newCtrl, dirCode, writeBit),
/// dirCode 0 -> head-1 (Nat truncation), 1 -> head+1, _ -> head; write at head.
fn tick(d: Delta, c: &Cfg) -> Cfg {
    let (nc, dir, wb) = d(c.ctrl, c.tape[c.head]);
    let nh = match dir {
        0 => c.head.saturating_sub(1),
        1 => c.head + 1,
        _ => c.head,
    };
    let mut tape = c.tape;
    tape[c.head] = wb;
    Cfg { ctrl: nc, head: nh, tape }
}

fn run(d: Delta, tape: Tape, steps: usize) -> Vec<Cfg> {
    let mut v = vec![Cfg { ctrl: 0, head: 0, tape }];
    for _ in 0..steps {
        let cur = *v.last().unwrap();
        v.push(tick(d, &cur));
    }
    v
}

/// AcceptsAt2: ctrl = 1 at tf, no IsHalt {1,2} strictly before.
fn accepts_at(v: &[Cfg], tf: usize) -> bool {
    v[tf].ctrl == 1 && (0..tf).all(|s| !is_halt(v[s].ctrl))
}

/// First time ctrl ∈ {1,2}, or None.
fn first_halt(v: &[Cfg]) -> Option<usize> {
    (0..v.len()).find(|&s| is_halt(v[s].ctrl))
}

fn cross_step(v: &[Cfg], k: usize, bnd: usize) -> Vec<(u32, u32)> {
    let (hk, h1, c1) = (v[k].head, v[k + 1].head, v[k + 1].ctrl);
    if hk <= bnd && bnd < h1 {
        vec![(c1, 1)]
    } else if h1 <= bnd && bnd < hk {
        vec![(c1, 0)]
    } else {
        vec![]
    }
}

fn cross_data(v: &[Cfg], bnd: usize, k: usize) -> Vec<(u32, u32)> {
    let mut out = Vec::new();
    for s in 0..k {
        out.extend(cross_step(v, s, bnd));
    }
    out
}

// ---- mm1Delta (M2B.lean L1401-1412) ---------------------------------------
fn mm1_delta(c: u32, b: bool) -> (u32, u32, bool) {
    match c {
        0 => if b { (4, 1, b) } else { (3, 1, b) },
        3 => if b { (5, 1, b) } else { (2, 2, b) },
        4 => if b { (6, 1, b) } else { (2, 2, b) },
        5 => if b { (7, 1, b) } else { (2, 2, b) },
        6 => if b { (8, 1, b) } else { (2, 2, b) },
        7 => if b { (2, 2, b) } else { (9, 1, b) },
        8 => if b { (10, 1, b) } else { (2, 2, b) },
        9 => if b { (2, 2, b) } else { (1, 2, b) },
        10 => if b { (2, 2, b) } else { (1, 2, b) },
        _ => (c, 2, b),
    }
}

// ---- mm2Step / mm2Delta (M2B.lean L1645-1669) ------------------------------
fn mm2_step(p: u32, ph: u32, b: bool) -> (u32, u32, bool) {
    match ph {
        0 => (3 + 8 * p + 1, 1, b),
        1 => (3 + 8 * ((p / 2) * 2 + (if b { 1 } else { 0 })) + 2, 1, b),
        2 => if b { (3 + 8 * p + 3, 1, b) } else { (2, 2, b) },
        3 => if b { (3 + 8 * p + 4, 1, b) } else { (2, 2, b) },
        4 => if b { (3 + 8 * p + 5, 1, b) } else { (2, 2, b) },
        5 => if b { (3 + 8 * p + 6, 1, b) } else { (2, 2, b) },
        6 => if b == (p % 2 == 1) { (3 + 8 * p + 7, 1, b) } else { (2, 2, b) },
        7 => if b == (p / 2 == 1) { (1, 2, b) } else { (2, 2, b) },
        _ => (2, 2, b),
    }
}

fn mm2_delta(c: u32, b: bool) -> (u32, u32, bool) {
    if c == 0 {
        (3 + 16 * (if b { 1 } else { 0 }) + 1, 1, b)
    } else if c == 1 || c == 2 {
        (c, 2, b)
    } else if c < 35 {
        mm2_step((c - 3) / 8, (c - 3) % 8, b)
    } else {
        (c, 2, b)
    }
}

fn bits(t: &Tape, n: usize) -> String {
    (0..n).map(|k| if t[k] { '1' } else { '0' }).collect()
}

fn ctrls(v: &[Cfg]) -> String {
    v.iter()
        .map(|c| c.ctrl.to_string())
        .collect::<Vec<_>>()
        .join(" ")
}

macro_rules! check {
    ($fails:expr, $cond:expr, $($arg:tt)*) => {
        if $cond {
            println!("  ok   {}", format!($($arg)*));
        } else {
            println!("  FAIL {}", format!($($arg)*));
            $fails += 1;
        }
    };
}

fn main() {
    println!("// Paper 2 — M4 probe: OTM2 crossing-sequence simulator");
    println!("// Adi (Noor Tauqir) — AGPLv3");
    println!();
    let mut fails = 0usize;

    // == 1. mm1 (Q=11, m=1, T=5) =============================================
    println!("== 1. mm1 (Q=11, m=1, T=5): the round-9 witness ==");
    for x in 0u32..2 {
        let tape = pal_tape(1, x);
        let v = run(mm1_delta, tape, 8);
        println!("  member x={} tape {}: ctrls {}", x, bits(&tape, 4), ctrls(&v));
        check!(fails, accepts_at(&v, 5), "member x={} accepts at t=5 (AcceptsAt2)", x);
    }
    for (x, y) in [(0u32, 1u32), (1, 0)] {
        let tape = splice(&pal_tape(1, x), &pal_tape(1, y), 2);
        let v = run(mm1_delta, tape, 8);
        println!("  splice ({},{}) tape {}: ctrls {}", x, y, bits(&tape, 4), ctrls(&v));
        check!(fails, v[4].ctrl == 2, "splice ({},{}) hits ctrl 2 at t=4", x, y);
        check!(fails, (5..8).all(|t| v[t].ctrl == 2), "splice ({},{}) absorbing through t=7", x, y);
    }

    // == 2. mm2 (Q=35, m=2, T=8) =============================================
    println!("== 2. mm2 (Q=35, m=2, T=8): the round-2 witness ==");
    for x in 0u32..4 {
        let tape = pal_tape(2, x);
        let v = run(mm2_delta, tape, 12);
        println!("  member x={} tape {}: ctrls {}", x, bits(&tape, 8), ctrls(&v));
        check!(fails, accepts_at(&v, 8), "member x={} accepts at t=8", x);
    }
    let mut nrej = 0usize;
    for x in 0u32..4 {
        for y in 0u32..4 {
            if x == y {
                continue;
            }
            let tape = splice(&pal_tape(2, x), &pal_tape(2, y), 4);
            let v = run(mm2_delta, tape, 12);
            let fh = first_halt(&v);
            let ok = match fh {
                Some(t) => t <= 8 && v[t].ctrl == 2 && (0..12).all(|s| v[s].ctrl != 1),
                None => false,
            };
            if ok {
                nrej += 1;
            }
            check!(fails, ok, "splice ({},{}) tape {} rejects (first halt {} <= 8, never ctrl 1)",
                x, y, bits(&tape, 8), match fh { Some(t) => t.to_string(), None => "none".into() });
        }
    }
    println!("  ({}/12 splices rejected)", nrej);

    // == 3. Crossing sequences (1-pass, injective) ===========================
    println!("== 3. Crossing sequences (mm2, bnd = 2m = 4, horizon 9) ==");
    let mut cs_set: Vec<Vec<(u32, u32)>> = Vec::new();
    for x in 0u32..4 {
        let v = run(mm2_delta, pal_tape(2, x), 9);
        let cs = cross_data(&v, 4, 9);
        println!("  x={}: cs = {:?}", x, cs);
        cs_set.push(cs);
    }
    let distinct: HashSet<&Vec<(u32, u32)>> = cs_set.iter().collect();
    check!(fails, distinct.len() == 4, "cs injective on x: {} distinct >= 2^m = 4", distinct.len());
    check!(fails, cs_set.iter().all(|cs| cs.len() <= 1), "1-pass: every cs has <= 1 crossing");

    // == 4. A3 mirror demo (m=2, x* = 2, y = 0) ==============================
    println!("== 4. A3 mirror demo (m=2, x* = 2^(m-1), y = 0): T >= 3m in action ==");
    let mt = pal_tape(2, 2);
    let st = splice(&mt, &pal_tape(2, 0), 4);
    println!("  member tape: {}", bits(&mt, 8));
    println!("  splice tape: {}", bits(&st, 8));
    let fd = (0..TL).position(|k| mt[k] != st[k]).unwrap();
    check!(fails, (0..6).all(|k| mt[k] == st[k]), "agree on cells 0..3m-1 (= 0..5)");
    check!(fails, fd == 6, "first differ at cell {} = 3m", fd);
    let vm = run(mm2_delta, mt, 10);
    let vs = run(mm2_delta, st, 10);
    println!("  member ctrls: {}", ctrls(&vm));
    println!("  splice ctrls: {}", ctrls(&vs));
    // A3 invariant, stated correctly: configs 0..6 agree on ctrl, head, and
    // cells 0..3m-1 (cells 3m..4m-1 differ from config 0 on but are never
    // visited before tick 3m; every write before then hits a cell < 3m with
    // the same value in both runs). A FULL-tape comparison would fail at
    // config 0 because of the unvisited suffix -- compare the prefix only.
    let same_at = |s: usize| {
        vm[s].ctrl == vs[s].ctrl
            && vm[s].head == vs[s].head
            && (0..3 * 2).all(|k| vm[s].tape[k] == vs[s].tape[k])
    };
    check!(fails, (0..7).all(|s| same_at(s)),
        "configs 0..6: ctrl, head, and cells 0..3m-1 identical");
    let diff_cfg = (0..10).position(|s| !same_at(s)).unwrap_or(10);
    check!(fails, diff_cfg == 7,
        "first divergence at config {} (tick 6 reads cell 3m: member bit 1, splice bit 0)",
        diff_cfg);
    check!(fails, accepts_at(&vm, 8) && 8 >= 3 * 2,
        "member accepts at 8 >= 3m = 6 (satisfier_time_lower consistent)");

    // == 5. palTape structure =================================================
    println!("== 5. palTape structure checks ==");
    for m in 1..=3usize {
        for x in 0u32..(1u32 << m) {
            let t = pal_tape(m, x);
            let ok = (0..4 * m).all(|k| t[k] == t[4 * m - 1 - k]);
            check!(fails, ok, "palTape {} {} is a palindrome (cell k <-> 4m-1-k)", m, x);
        }
    }
    let mut tapes: Vec<String> = Vec::new();
    for x in 0u32..4 {
        tapes.push(bits(&pal_tape(2, x), 8));
    }
    for x in 0u32..4 {
        for y in 0u32..4 {
            if x != y {
                tapes.push(bits(&splice(&pal_tape(2, x), &pal_tape(2, y), 4), 8));
            }
        }
    }
    let uniq: HashSet<String> = tapes.iter().cloned().collect();
    check!(fails, uniq.len() == 16, "16 distinct tapes (4 members + 12 splices), got {}", uniq.len());

    println!();
    if fails == 0 {
        println!("ALL CHECKS PASS");
    } else {
        println!("{} CHECK(S) FAILED", fails);
        std::process::exit(1);
    }
}

// AGPLv3 — Copyright (C) 2026 Adi (Noor Tauqir).
