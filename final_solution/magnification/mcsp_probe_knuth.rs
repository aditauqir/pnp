/*
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

mcsp_probe_knuth.rs -- formula-size oracle for n-input MCSP (n = 3, 4).

WHAT THIS COMPUTES.  For every Boolean function f on n variables it computes
the minimum number of binary gates in a FORMULA (a tree: no gate sharing).
It prints the exact per-size distribution for n = 3 and n = 4 and exits
non-zero unless both match the published counts below.

MODEL (mirrors Part A of mcsp_probe_sharing.rs, bit for bit).  Truth tables
are u8 (n = 3, complement mask 0xFF) or u16 (n = 4, mask 0xFFFF); bit r is
the output on assignment r, little endian.  A gate applies one of the 10
non-degenerate binary Boolean functions of its two inputs:
  a&b, a&!b, !a&b, !a&!b, a|b, a|!b, !a|b, !a|!b, a^b, a^!b.
Constants 0/1 and all projections (and their negations) are free; NOT on any
wire is free, so t and t^mask are the same cost and are represented by the
canonical rep min(t, t^mask).  Formulas are TREES: the two child subformulas
are disjoint, so their gate counts add.

SIZE-CLASS ALGORITHM (not a level BFS).  L_s holds the canonical tables whose
formula size is exactly s, where size 1 = free leaves (0 gates).  A gate on
children of sizes i and j has size i + j: the children contain (i-1)+(j-1)
gates and the new gate adds one, so the reported size is (i+j-1)+1 = i+j.
(Equivalently, in internal gate-count terms, children with counts g1+g2=k-1
produce size k+1.)  For each k = 2, 3, ... we pair L_i x L_{k-i}, i in 1..k,
apply the 10 ops, canonicalize, and keep only tables not seen at a smaller
size.  First discovery is minimal, because a size-k formula's root splits
its gates between its two children exactly this way.

THE BUG THIS REPLACES.  The old probe ran a level-set BFS pairing level-k
with level-j and charging k+j+1, which conflated gate LAYERS with gate COUNTS
and printed the wrong n = 4 distribution (10/60/1458/56456/7552).  A BFS over
"already computed functions" is also a DAG search, not a formula search:
it silently allows a later gate to reuse an earlier gate's output.  This
probe uses disjoint size classes and therefore computes tree (formula) size.

VALIDATION TARGETS (published exact counts; mismatch => exit code 1):
  n = 4, sizes 1..8: 10 60 456 2474 10624 24184 24640 3088  (sum 65536)
  n = 3, sizes 1..5: 8 30 114 80 24                          (sum 256)
    [Knuth TAOCP 4A 7.1.2; Saarinen 2006; Seidler 2023, Table 4]

Build: rustup run stable-x86_64-pc-windows-gnu rustc -O mcsp_probe_knuth.rs -o mcsp_probe_knuth.exe
Run:   .\mcsp_probe_knuth.exe
*/

#![forbid(unsafe_code)]

use std::collections::HashSet;
use std::hash::Hash;
use std::ops::BitXor;

/// Canonical representative of a table up to free global NOT.
fn canon<T: Copy + Ord + BitXor<Output = T>>(t: T, mask: T) -> T {
    let n = t ^ mask;
    if n < t { n } else { t }
}

/// The exact formula-size oracle.  `dist[t] = 0` means "not seen yet";
/// otherwise it is the reported size (free leaves = 1).  `cands` supplies
/// the 10 non-degenerate ops for the concrete table width.
fn oracle<T>(
    ntab: usize,
    mask: T,
    leaves: Vec<T>,
    cands: fn(T, T) -> [T; 10],
) -> (Vec<usize>, Vec<u8>)
where
    T: Copy + Eq + Hash + Ord + Into<usize> + BitXor<Output = T>,
{
    let mut dist = vec![0u8; ntab];

    let mut leafset = HashSet::new();
    for t in leaves {
        leafset.insert(canon(t, mask));
    }
    let mut l1: Vec<T> = leafset.into_iter().collect();
    l1.sort_unstable();
    for &c in &l1 {
        dist[c.into()] = 1;
        dist[(c ^ mask).into()] = 1;
    }
    let mut levels: Vec<Vec<T>> = vec![l1];

    let mut k = 2usize;
    loop {
        let mut newset = HashSet::new();
        for i in 1..k {
            let left = &levels[i - 1];
            let right = &levels[k - i - 1];
            for &a in left {
                for &b in right {
                    for c in cands(a, b) {
                        let cc = canon(c, mask);
                        if dist[cc.into()] == 0 {
                            newset.insert(cc);
                        }
                    }
                }
            }
        }
        if newset.is_empty() {
            break;
        }
        let mut newv: Vec<T> = newset.into_iter().collect();
        newv.sort_unstable();
        for &c in &newv {
            dist[c.into()] = k as u8;
            dist[(c ^ mask).into()] = k as u8;
        }
        levels.push(newv);
        k += 1;
    }

    let mut counts = vec![0usize; levels.len()];
    for &d in &dist {
        if d > 0 {
            counts[d as usize - 1] += 1;
        }
    }
    (counts, dist)
}

fn var_u8(nv: usize, i: usize) -> u8 {
    let mut t = 0u8;
    for r in 0..(1usize << nv) {
        if (r >> i) & 1 == 1 {
            t |= 1u8 << r;
        }
    }
    t
}

fn var_u16(nv: usize, i: usize) -> u16 {
    let mut t = 0u16;
    for r in 0..(1usize << nv) {
        if (r >> i) & 1 == 1 {
            t |= 1u16 << r;
        }
    }
    t
}

// u8 complement already stays within 0xFF; u16 complement within 0xFFFF.
fn cands_u8(a: u8, b: u8) -> [u8; 10] {
    let (na, nb) = (!a, !b);
    [
        a & b, a & nb, na & b, na & nb, a | b, a | nb, na | b, na | nb, a ^ b, a ^ nb,
    ]
}

fn cands_u16(a: u16, b: u16) -> [u16; 10] {
    let (na, nb) = (!a, !b);
    [
        a & b, a & nb, na & b, na & nb, a | b, a | nb, na | b, na | nb, a ^ b, a ^ nb,
    ]
}

fn report(n: usize, counts: &[usize], expected: &[usize]) -> bool {
    println!("\nn = {} ({} functions):", n, 1usize << (1usize << n));
    print!("  size       :");
    for s in 1..=counts.len() {
        print!(" {:>6}", s);
    }
    println!();
    print!("  computed   :");
    for &c in counts {
        print!(" {:>6}", c);
    }
    println!();
    print!("  published  :");
    for &c in expected {
        print!(" {:>6}", c);
    }
    println!();
    let sum: usize = counts.iter().sum();
    println!("  sum = {} (expected {})", sum, 1usize << (1usize << n));
    let ok = counts == expected;
    println!("  VALIDATION: {}", if ok { "PASS" } else { "FAIL" });
    ok
}

fn main() {
    let t0 = std::time::Instant::now();
    eprintln!("  computing n = 3 formula classes ...");
    let mut leaves3 = vec![0u8];
    for i in 0..3 {
        leaves3.push(var_u8(3, i));
    }
    let (d3, _) = oracle(256, 0xFFu8, leaves3, cands_u8);

    eprintln!("  computing n = 4 formula classes ...");
    let mut leaves4 = vec![0u16];
    for i in 0..4 {
        leaves4.push(var_u16(4, i));
    }
    let (d4, _) = oracle(65536, 0xFFFFu16, leaves4, cands_u16);

    println!("=== mcsp_probe_knuth: exact FORMULA-size oracle (trees, no sharing) ===");
    println!("Model: 10 non-degenerate binary ops; 0/1 and NOT free; canonical min(t, t^mask).");
    println!("Size 1 = free leaves; a gate on children of sizes i and j has size i+j.");
    println!("Published: Knuth TAOCP 4A 7.1.2 / Saarinen 2006 / Seidler 2023 Table 4.");

    let exp3 = [8usize, 30, 114, 80, 24];
    let exp4 = [10usize, 60, 456, 2474, 10624, 24184, 24640, 3088];
    let ok3 = report(3, &d3, &exp3);
    let ok4 = report(4, &d4, &exp4);

    println!("\nNote (informational, not validated): Knuth/Saarinen/Seidler 2023 published");
    println!("DAG (circuit) counts for n = 4, sizes 1..8:");
    println!("  10 / 60 / 456 / 2474 / 10624 / 24184 / 25008 / 2720");
    println!("They diverge from the formula counts at size 7 (25008 vs 24640, gap 368):");
    println!("gate sharing strictly helps there.  The companion probe");
    println!("mcsp_probe_sharing.rs handles the DAG side and exhibits an explicit witness");
    println!("with DAG size 6 / formula size 7.");
    println!("\nelapsed: {:.2}s", t0.elapsed().as_secs_f64());

    if !(ok3 && ok4) {
        eprintln!("VALIDATION FAILED: n=3 PASS={}, n=4 PASS={}", ok3, ok4);
        std::process::exit(1);
    }
    println!("BOTH VALIDATIONS: PASS");
}
