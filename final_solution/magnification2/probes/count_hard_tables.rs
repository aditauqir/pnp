// ============================================================================
// Paper 2 — M4 probe: MCSP hardness census at small n
//
// "Adi (Noor Tauqir)" — AGPLv3.
//
// Exhaustive enumeration of well-formed circuits in Paper 1's gate model
// (`paper1/magnification.lean` L79-165):
//   Gate   = const b | var i | and2 a b | or2 a b | not1 a
//   wfAt g i : and2/or2/not1 reference positions < i (const/var unconstrained)
//   evalCircuit = value of the LAST gate; empty list -> false
//   decodeRow n r : variable i = testBit r i (little endian)
//   MCSP n s T : T.size = 2^n ∧ ∃ gs, gs.length ≤ s ∧ gs.wfCircuit ∧
//                ∀ r < 2^n, evalCircuit n gs (decodeRow n r) = T[r]!
//
// Semantics notes (verified against the defs):
//   * `var i` with i ≥ n reads false, so {var 0..n} is a semantically complete
//     choice set (var n stands for every i ≥ n).
//   * Well-formed circuits of length ≤ s are exactly the DFS trees below:
//     position i offers  const(2) + var(n+1) + and2(i²) + or2(i²) + not1(i)
//     choices  =>  B_i = 2 + (n+1) + 2i² + i.
//
// Census per (n, s):
//   D(n, s)   = #tables T with MCSP n s T   (EXACT, by enumeration)
//   paths(s)  = 1 + Σ_{k<s} Π_{i<k} B_i     (analytic circuit-count bound)
//   hard(n,s) = 2^{2^n} - D(n, s)           (#tables with NO size-s circuit)
// Cross-checks: D ≤ paths (must hold); leaves enumerated = paths (must hold);
// a CONCRETE hard table (smallest missing index) is printed, witnessing
// `exists_hard_table` by hand.
//
// Caps (matrix fits u128: rows-per-circuit ≤ 128 / 2^n):
//   n = 3 (8-bit rows):  s ≤ 7   (56 bits)
//   n = 4 (16-bit rows): s ≤ 5   (80 bits)
//   n = 5 (32-bit rows): s ≤ 4   (128 bits)
// ============================================================================

use std::collections::HashSet;
use std::time::Instant;

/// Truth table of `var j` as a bitmask over assignment-rows r < 2^n:
/// bit r = testBit r j (little endian, matching decodeRow). j = n gives 0.
fn varrow(n: usize, j: usize) -> u128 {
    let rows = 1usize << n;
    let mut m: u128 = 0;
    for r in 0..rows {
        if (r >> j) & 1 == 1 {
            m |= 1u128 << r;
        }
    }
    m
}

/// Number of gate choices at position i (0-based), n variables.
fn bcount(n: usize, i: usize) -> u128 {
    2 + (n as u128 + 1) + 2 * (i as u128) * (i as u128) + (i as u128)
}

/// Analytic bound: circuits of length ≤ smax (incl. the empty circuit).
fn paths_bound(n: usize, smax: usize) -> u128 {
    let mut total: u128 = 1; // empty circuit
    let mut prod: u128 = 1;
    for i in 0..smax {
        prod *= bcount(n, i);
        total += prod;
    }
    total
}

struct Ctx {
    n: usize,
    rows: usize,
    full: u128,
    vars: Vec<u128>,
    smax: usize,
    tables: HashSet<u32>,
    leaves: u64,
}

impl Ctx {
    /// Append `row` as the gate at position `pos`, record the resulting
    /// table (last gate = position pos), and recurse to pos+1 if allowed.
    #[inline]
    fn extend(&mut self, m: u128, pos: usize, row: u128) {
        let m2 = m | (row << (pos * self.rows));
        let table = ((m2 >> (pos * self.rows)) & self.full) as u32;
        self.tables.insert(table);
        self.leaves += 1;
        if pos + 1 < self.smax {
            self.dfs(m2, pos + 1);
        }
    }

    fn dfs(&mut self, m: u128, pos: usize) {
        let full = self.full;
        // const true / const false
        self.extend(m, pos, full);
        self.extend(m, pos, 0);
        // var j, j = 0..=n  (var n stands for every i ≥ n: reads false)
        let nvars = self.n + 1;
        for j in 0..nvars {
            let v = self.vars[j];
            self.extend(m, pos, v);
        }
        // and2 / or2 over earlier positions, not1 over earlier positions
        for a in 0..pos {
            let ra = (m >> (a * self.rows)) & full;
            for b in 0..pos {
                let rb = (m >> (b * self.rows)) & full;
                self.extend(m, pos, ra & rb);
                self.extend(m, pos, ra | rb);
            }
            self.extend(m, pos, (!ra) & full);
        }
    }
}

fn census(n: usize, smax: usize) {
    let rows = 1usize << n;
    let full: u128 = (1u128 << rows) - 1;
    let vars: Vec<u128> = (0..=n).map(|j| varrow(n, j)).collect();
    let mut ctx = Ctx {
        n,
        rows,
        full,
        vars,
        smax,
        tables: HashSet::new(),
        leaves: 0,
    };
    ctx.tables.insert(0); // empty circuit -> all-false table
    let t0 = Instant::now();
    ctx.dfs(0, 0);
    let ms = t0.elapsed().as_millis();

    let ntables: u128 = 1u128 << (rows as u128); // 2^{2^n} tables
    let d = ctx.tables.len() as u128;
    let paths = paths_bound(n, smax);
    let hard = ntables - d;
    println!(
        "n={} smax={} rows={}  D={}/{}  hard={}  paths={}",
        n,
        smax,
        rows,
        d,
        ntables,
        hard,
        paths
    );
    println!(
        "  leaves={} (must equal paths-1={}... incl empty: paths={})  {} ms  D<=paths: {}",
        ctx.leaves,
        paths - 1,
        paths,
        ms,
        if (d as u128) <= paths { "YES" } else { "NO!!" }
    );
    // Concrete hard table: smallest table index t not in D.
    // Table t: row r' = testBit t r'.  Witness of `exists_hard_table`.
    let mut missing: Option<u32> = None;
    for t in 0u32.. {
        if !ctx.tables.contains(&t) {
            missing = Some(t);
            break;
        }
    }
    match missing {
        Some(t) => {
            // Print the table as row bits for auditability (first 16 rows).
            let mut s = String::new();
            for r in 0..std::cmp::min(rows, 16) {
                s.push(if (t >> r) & 1 == 1 { '1' } else { '0' });
            }
            println!(
                "  CONCRETE HARD TABLE: index {} (bits {}...) — ¬MCSP {} {} T",
                t,
                s,
                n,
                smax
            );
        }
        None => println!("  (census saturated: every table has a size-{} circuit)", smax),
    }
    // Per-length B_i table for the report.
    let bs: Vec<String> = (0..smax).map(|i| format!("B{}={}", i, bcount(n, i))).collect();
    println!("  choices: {}", bs.join(" "));
}

fn main() {
    println!("// Paper 2 — M4 probe: MCSP hardness census (gate model = Paper 1)");
    println!("// Adi (Noor Tauqir) — AGPLv3");
    println!();
    census(3, 6);
    println!();
    census(3, 7);
    println!();
    census(4, 5);
    println!();
    census(5, 4);
}

// AGPLv3 — Copyright (C) 2026 Adi (Noor Tauqir).
