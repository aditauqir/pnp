/*
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

MCSP circuit-size probe (companion to final_solution/magnification/).

For every Boolean function on n <= 4 variables, compute the minimum
number of fan-in-2 AND/OR/NOT gates needed to build it, by Dijkstra over
the 2^(2^n) truth tables.  Model (documented in probe_results.md):

  * a circuit is built by the concatenation recurrence
        R(const b) = R(var i) = 0,
        R(not f)   = R(f) + 1,
        R(f op g)  = R(f) + R(g) + 1     for op in {and, or};
    R(f) is therefore the least gate count of a circuit in which the two
    subcircuits feeding the last gate are built independently.  This
    upper-bounds the true circuit complexity C(f) (equality whenever an
    optimal circuit needs no gate sharing) and matches the Lean model up
    to the convention that List.length counts variables and constants
    as list entries while R counts only AND/OR/NOT gates.

  * truth tables: function on n vars <-> u16 (n <= 4), bit r of the table
    is the value at assignment r (little endian, variable i = bit i of r).

n = 5 is not enumerated here (2^32 functions); the results file reports
the Lupanov-style upper bound and the n = 4 cross-correlation instead.

Build:  rustc -O mcsp_probe.rs -o mcsp_probe.exe
Run:    mcsp_probe.exe            (prints the report to stdout)
*/

#![forbid(unsafe_code)]

/// Number of variables.
const NVARS: usize = 4;
/// Number of truth tables for NVARS variables.
const NTAB: usize = 1 << (1 << NVARS); // 65536
/// Saturation value for "unsettled".
const UNSET: u8 = 255;

/// Truth table of the projection variable `i`: bit r is bit i of r.
fn var_table(i: usize) -> u16 {
    let mut t = 0u16;
    for r in 0u16..(1u16 << NVARS) {
        if (r >> i) & 1 == 1 {
            t |= 1u16 << r;
        }
    }
    t
}

/// Minimum gate count of every function on NVARS variables, by Dijkstra
/// over truth tables with a bucket queue (gate counts are small).
fn dijkstra() -> Vec<u8> {
    let mut best = vec![UNSET; NTAB];
    // bucket queue: buckets[v] holds tables whose current bound is v
    let mut buckets: Vec<Vec<u32>> = vec![Vec::new(); 64];
    let mut done = vec![false; NTAB];
    let mut finalized: Vec<u32> = Vec::with_capacity(NTAB);

    let push = |best: &mut Vec<u8>, buckets: &mut Vec<Vec<u32>>, t: u32, v: u8| {        best[t as usize] = v;
        buckets[v as usize].push(t);
    };

    // base functions at cost 0: the two constants and the projections
    push(&mut best, &mut buckets, 0x0000, 0);
    push(&mut best, &mut buckets, 0xFFFF, 0);
    for i in 0..NVARS {
        let t = var_table(i) as u32;
        push(&mut best, &mut buckets, t, 0);
    }

    let mut v: usize = 0;
    loop {
        while v < buckets.len() && buckets[v].is_empty() {
            v += 1;
        }
        if v >= buckets.len() {
            break;
        }
        // drain bucket v
        let queue = std::mem::take(&mut buckets[v]);
        for t in queue {
            if done[t as usize] || best[t as usize] != v as u8 {
                continue; // stale entry
            }
            let tv = v as u8;
            // pair relaxation against every already-finalized function
            for &g in finalized.iter() {
                let gu = best[g as usize];
                let a = (t & g) as u16;
                let cand = tv + gu + 1;
                if cand < best[a as usize] {
                    push(&mut best, &mut buckets, a as u32, cand);
                }
                let b = (t | g) as u16;
                if cand < best[b as usize] {
                    push(&mut best, &mut buckets, b as u32, cand);
                }
            }
            // NOT relaxation
            let nt = (!t as u16) as u32;
            if tv + 1 < best[nt as usize] {
                push(&mut best, &mut buckets, nt, tv + 1);
            }
            done[t as usize] = true;
            finalized.push(t);
        }
    }
    best
}

/// Symmetric summary of the size distribution.
fn report(best: &[u8]) {
    let mut hist = [0usize; 32];
    let mut hardest: Vec<(u8, u16)> = Vec::new();
    for (t, &b) in best.iter().enumerate() {
        assert!(b != UNSET, "table {} unsettled", t);
        hist[b as usize] += 1;
        if b >= 6 {
            hardest.push((b, t as u16));
        }
    }
    hardest.sort();
    println!("size distribution over all {NTAB} functions on {NVARS} vars:");
    for (s, c) in hist.iter().enumerate() {
        if *c > 0 {
            println!("  R = {s:2}: {c}");
        }
    }
    let maxs = hist.iter().enumerate().filter(|(_, c)| **c > 0).last().unwrap().0 as u8;
    println!("max R = {maxs}");
    println!("\nfunctions with R >= 6 ({} total), first 20 by size:", hardest.len());
    for (s, t) in hardest.iter().take(20) {
        println!("  R = {s}: table 0x{t:04X}");
    }
}

fn main() {
    let t0 = std::time::Instant::now();
    let best = dijkstra();
    println!("dijkstra done in {:.2?}\n", t0.elapsed());
    report(&best);

    // spot checks against hand-computed values
    println!("\nspot checks:");
    let x0 = var_table(0);
    let x1 = var_table(1);
    println!("  R(x0)        = {}", best[x0 as usize]);
    println!("  R(not x0)    = {}", best[(!x0) as usize]);
    println!("  R(x0 and x1) = {}", best[(x0 & x1) as usize]);
    println!("  R(x0 or x1)  = {}", best[(x0 | x1) as usize]);
    let xor01 = x0 ^ x1;
    println!("  R(x0 xor x1) = {} (expect 4)", best[xor01 as usize]);
    // parity of all four variables
    let mut par = 0u16;
    for r in 0u16..(1u16 << NVARS) {
        if (r.count_ones() & 1) == 1 {
            par |= 1u16 << r;
        }
    }
    println!("  R(parity4)   = {} ", best[par as usize]);
    // majority of 4: at least 2 of 4 true -- depends on all vars
    let mut maj = 0u16;
    for r in 0u16..(1u16 << NVARS) {
        if r.count_ones() >= 2 {
            maj |= 1u16 << r;
        }
    }
    println!("  R(majority4) = {} ", best[maj as usize]);
    // the n=4 hard function used by the Fourier probe cross-correlation:
    // hardest table by R (ties broken by table value)
    let mut hard_t: u16 = 0;
    let mut hard_s = 0u8;
    for (t, &b) in best.iter().enumerate() {
        if b > hard_s || (b == hard_s && hard_t == 0) {
            hard_s = b;
            hard_t = t as u16;
        }
    }
    println!("  hardest table: 0x{hard_t:04X} with R = {hard_s}");
}
