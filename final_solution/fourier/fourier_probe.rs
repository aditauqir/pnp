/*
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

Complex-number / Fourier spectral probe, companion to final_solution/fourier/
and final_solution/magnification/.  For every one of the 2^16 four-variable
Boolean functions we compute its exact circuit size R(f) (the Dijkstra model
of magnification/mcsp_probe.rs) and cross-correlate it with spectral measures
of the complex DFT of the 0/1 encoding, plus the Walsh spectrum of the +/-1
encoding.  This is empirical terrain data, not a lower-bound proof.
*/

#![forbid(unsafe_code)]

use std::time::Instant;

/// Number of input variables.
const NVARS: usize = 4;
/// Signal length of the DFT / Walsh transform.
const N: usize = 1 << NVARS;
/// Number of truth tables for NVARS variables.
const NTAB: usize = 1 << N;
/// Saturation marker used by the circuit-size Dijkstra.
const UNSET: u8 = 255;
/// 2*pi.
const TAU: f64 = std::f64::consts::PI * 2.0;

/// A complex number as a pair of f64 coordinates.
#[derive(Clone, Copy)]
struct C {
    re: f64,
    im: f64,
}

impl C {
    /// Construct a complex number from its coordinates.
    fn new(re: f64, im: f64) -> C {
        C { re, im }
    }
    /// Complex addition.
    fn add(self, other: C) -> C {
        C::new(self.re + other.re, self.im + other.im)
    }
    /// Complex multiplication (a+bi)(c+di) = (ac-bd) + (ad+bc)i.
    fn mul(self, other: C) -> C {
        C::new(
            self.re * other.re - self.im * other.im,
            self.re * other.im + self.im * other.re,
        )
    }
    /// Complex conjugation.
    fn conj(self) -> C {
        C::new(self.re, -self.im)
    }
    /// Squared modulus |z|^2.
    fn abs2(self) -> f64 {
        self.re * self.re + self.im * self.im
    }
    /// Modulus |z|.
    fn abs(self) -> f64 {
        self.abs2().sqrt()
    }
    /// e^(i*theta) via Euler's formula.
    fn exp(theta: f64) -> C {
        C::new(theta.cos(), theta.sin())
    }
}

/// Precomputed twiddles exp(-2*pi*i*k*r/N) for k,r in 0..N.
fn twiddles() -> [[C; N]; N] {
    let mut tw = [[C::new(0.0, 0.0); N]; N];
    for k in 0..N {
        for r in 0..N {
            let angle = -TAU * ((k * r) % N) as f64 / (N as f64);
            tw[k][r] = C::exp(angle);
        }
    }
    tw
}

/// The 0/1 signal x(r) = bit r of the truth table.
fn signal01(table: u16) -> [f64; N] {
    let mut x = [0.0; N];
    for r in 0..N {
        x[r] = ((table >> r) & 1) as f64;
    }
    x
}

/// The +/-1 Walsh signal w(r) = 1 - 2*f(r).
fn walsh_signal(table: u16) -> [i64; N] {
    let mut w = [0i64; N];
    for r in 0..N {
        w[r] = if (table >> r) & 1 == 1 { -1 } else { 1 };
    }
    w
}

/// Naive O(N^2) Walsh-Hadamard transform: sum_r (-1)^popcount(k&r) * a[r].
fn walsh_naive(a: &[i64; N]) -> [i64; N] {
    let mut out = [0i64; N];
    for k in 0..N {
        let mut sum = 0i64;
        for r in 0..N {
            let sign = if (k & r).count_ones() & 1 == 0 { 1 } else { -1 };
            sum += sign * a[r];
        }
        out[k] = sum;
    }
    out
}

/// Fast O(N log N) Walsh-Hadamard butterfly transform.
fn walsh_fast(a: [i64; N]) -> [i64; N] {
    let mut b = a;
    let mut h = 1usize;
    while h < N {
        for base in (0..N).step_by(2 * h) {
            for j in 0..h {
                let u = b[base + j];
                let v = b[base + j + h];
                b[base + j] = u + v;
                b[base + j + h] = u - v;
            }
        }
        h *= 2;
    }
    b
}

/// Complex DFT xhat(k) = sum_r x(r) * exp(-2*pi*i*k*r/N).
fn dft_complex(x: &[f64; N], tw: &[[C; N]; N]) -> [C; N] {
    let mut out = [C::new(0.0, 0.0); N];
    for k in 0..N {
        let mut sum = C::new(0.0, 0.0);
        for r in 0..N {
            sum = sum.add(C::new(x[r], 0.0).mul(tw[k][r]));
        }
        out[k] = sum;
    }
    out
}

/// Truth table of projection variable i: bit r is bit i of r.
fn var_table(i: usize) -> u16 {
    let mut t = 0u16;
    for r in 0u16..(1u16 << NVARS) {
        if (r >> i) & 1 == 1 {
            t |= 1u16 << r;
        }
    }
    t
}

/// Minimum fan-in-2 AND/OR/NOT gate count of every 4-variable function.
/// Adapted verbatim from magnification/mcsp_probe.rs (Dijkstra + bucket queue).
fn dijkstra() -> Vec<u8> {
    let mut best = vec![UNSET; NTAB];
    let mut buckets: Vec<Vec<u32>> = vec![Vec::new(); 64];
    let mut done = vec![false; NTAB];
    let mut finalized: Vec<u32> = Vec::with_capacity(NTAB);

    fn push(best: &mut Vec<u8>, buckets: &mut Vec<Vec<u32>>, t: u32, v: u8) {
        best[t as usize] = v;
        buckets[v as usize].push(t);
    }

    push(&mut best, &mut buckets, 0x0000, 0);
    push(&mut best, &mut buckets, 0xFFFF, 0);
    for idx in 0..NVARS {
        let t = var_table(idx) as u32;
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
        let queue = std::mem::take(&mut buckets[v]);
        for t in queue {
            if done[t as usize] || best[t as usize] != v as u8 {
                continue;
            }
            let tv = v as u8;
            for &g in finalized.iter() {
                let gu = best[g as usize];
                let cand = tv + gu + 1;
                let a = (t & g) as u16;
                if cand < best[a as usize] {
                    push(&mut best, &mut buckets, a as u32, cand);
                }
                let b = (t | g) as u16;
                if cand < best[b as usize] {
                    push(&mut best, &mut buckets, b as u32, cand);
                }
            }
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

/// Spectral measures of the complex DFT of the 0/1 encoding.
struct Measures {
    /// Energy outside the DC term, as a fraction of total energy.
    variance: f64,
    /// Sum of Fourier magnitudes divided by sqrt(energy) (scale invariant).
    l1_ratio: f64,
    /// Fourth-moment concentration sum|X|^4 / (sum|X|^2)^2.
    kurtosis: f64,
    /// Largest single |X_k|^2 as a fraction of total energy.
    max_weight: f64,
}

/// Compute the four spectral measures for one truth table.
fn measures(table: u16, tw: &[[C; N]; N]) -> Measures {
    let x = signal01(table);
    let xhat = dft_complex(&x, tw);
    let mut energy = 0.0f64;
    let mut l1 = 0.0f64;
    let mut fourth = 0.0f64;
    let mut max2 = 0.0f64;
    for k in 0..N {
        let a2 = xhat[k].abs2();
        energy += a2;
        l1 += xhat[k].abs();
        fourth += a2 * a2;
        if a2 > max2 {
            max2 = a2;
        }
    }
    if energy <= 0.0 {
        return Measures {
            variance: 0.0,
            l1_ratio: 0.0,
            kurtosis: 0.0,
            max_weight: 0.0,
        };
    }
    let dc = xhat[0].abs2();
    Measures {
        variance: (energy - dc) / energy,
        l1_ratio: l1 / energy.sqrt(),
        kurtosis: fourth / (energy * energy),
        max_weight: max2 / energy,
    }
}

/// Streaming Pearson accumulator for one measure against circuit size.
#[derive(Default)]
struct Corr {
    n: f64,
    sum_r: f64,
    sum_m: f64,
    sum_rr: f64,
    sum_mm: f64,
    sum_rm: f64,
}

impl Corr {
    /// Add one (circuit size, measure) observation.
    fn add(&mut self, r: u8, m: f64) {
        let r = r as f64;
        self.n += 1.0;
        self.sum_r += r;
        self.sum_m += m;
        self.sum_rr += r * r;
        self.sum_mm += m * m;
        self.sum_rm += r * m;
    }
    /// Pearson correlation coefficient.
    fn pearson(&self) -> f64 {
        let num = self.n * self.sum_rm - self.sum_r * self.sum_m;
        let vr = self.n * self.sum_rr - self.sum_r * self.sum_r;
        let vm = self.n * self.sum_mm - self.sum_m * self.sum_m;
        if vr <= 0.0 || vm <= 0.0 {
            0.0
        } else {
            num / (vr * vm).sqrt()
        }
    }
}

/// Per-bucket running means for R = 0..=19.
#[derive(Clone, Default)]
struct Bucket {
    count: usize,
    v: f64,
    l1: f64,
    k: f64,
    w: f64,
}

impl Bucket {
    /// Add one observation to the bucket.
    fn add(&mut self, m: &Measures) {
        self.count += 1;
        self.v += m.variance;
        self.l1 += m.l1_ratio;
        self.k += m.kurtosis;
        self.w += m.max_weight;
    }
    /// Return the means, or zeros for an empty bucket.
    fn means(&self) -> (f64, f64, f64, f64) {
        if self.count == 0 {
            (0.0, 0.0, 0.0, 0.0)
        } else {
            let c = self.count as f64;
            (self.v / c, self.l1 / c, self.k / c, self.w / c)
        }
    }
}

/// The parity-of-four-variables truth table.
fn parity_table() -> u16 {
    let mut t = 0u16;
    for r in 0u16..(1u16 << NVARS) {
        if r.count_ones() & 1 == 1 {
            t |= 1u16 << r;
        }
    }
    t
}

/// The majority-of-four truth table (at least two inputs true).
fn majority_table() -> u16 {
    let mut t = 0u16;
    for r in 0u16..(1u16 << NVARS) {
        if r.count_ones() >= 2 {
            t |= 1u16 << r;
        }
    }
    t
}

/// Print the top-3 Fourier frequencies and the summary measures for one table.
fn highlight(name: &str, table: u16, best: &[u8], tw: &[[C; N]; N]) {
    let x = signal01(table);
    let xhat = dft_complex(&x, tw);
    let m = measures(table, tw);
    let mut ranked: Vec<(f64, usize)> = (0..N).map(|k| (xhat[k].abs2(), k)).collect();
    ranked.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    println!(
        "  {name:<12} table 0x{table:04X} R={:2} weight={:2} V={:.4} L1r={:.3} K={:.4} Wmax={:.4}",
        best[table as usize],
        x.iter().sum::<f64>() as usize,
        m.variance,
        m.l1_ratio,
        m.kurtosis,
        m.max_weight
    );
    for &(a2, k) in ranked.iter().take(3) {
        println!(
            "      DFT k={k:2}  |X_k|={:8.4}  |X_k|^2/E={:.4}",
            a2.sqrt(),
            a2 / (N * (x.iter().sum::<f64>() as usize)) as f64
        );
    }
    let wspec = walsh_fast(walsh_signal(table));
    let mut wranked: Vec<(i64, usize)> = (0..N).map(|k| (wspec[k].abs(), k)).collect();
    wranked.sort_by(|a, b| b.0.cmp(&a.0));
    print!("      Walsh top-3:");
    for &(mag, k) in wranked.iter().take(3) {
        print!("  k={k:2} W={mag:3}");
    }
    println!();
}

fn main() {
    let started = Instant::now();
    let tw = twiddles();
    let best = dijkstra();
    println!("dijkstra done in {:.2?}", started.elapsed());

    let parity = parity_table();
    let majority = majority_table();
    let hard: u16 = 0x29D6;
    assert_eq!(best[parity as usize], 18);
    assert_eq!(best[majority as usize], 7);
    assert_eq!(best[hard as usize], 19);

    // Validate the two Walsh implementations on a handful of tables.
    for t in [0x0000u16, 0xFFFF, 0xAA55, parity, majority, hard] {
        assert_eq!(walsh_fast(walsh_signal(t)), walsh_naive(&walsh_signal(t)));
    }
    println!("Walsh fast == naive on 6 spot tables: OK");

    // Conjugate symmetry of the DFT of a real signal, checked once.
    let xp = signal01(parity);
    let xhp = dft_complex(&xp, &tw);
    for k in 1..N {
        let a = xhp[k];
        let b = xhp[(N - k) % N].conj();
        assert!((a.re - b.re).abs() < 1e-9 && (a.im - b.im).abs() < 1e-9);
    }
    println!("DFT conjugate symmetry on parity4: OK");

    let mut walsh_max_err = 0.0f64;
    let mut dft_max_err = 0.0f64;
    let mut buckets = vec![Bucket::default(); 20];
    let mut cv = Corr::default();
    let mut cl = Corr::default();
    let mut ck = Corr::default();
    let mut cw = Corr::default();

    for table in 0u32..(NTAB as u32) {
        let t = table as u16;

        // Walsh Parseval: sum_k W[k]^2 = N * sum_r w[r]^2.
        let w = walsh_signal(t);
        let spec = walsh_fast(w);
        let lhs: i64 = spec.iter().map(|v| v * v).sum();
        let rhs: i64 = N as i64 * w.iter().map(|v| v * v).sum::<i64>();
        let err = (lhs - rhs).abs() as f64 / rhs.max(1) as f64;
        if err > walsh_max_err {
            walsh_max_err = err;
        }

        // Complex DFT Parseval for the 0/1 encoding.
        let x = signal01(t);
        let xh = dft_complex(&x, &tw);
        let lhsf: f64 = xh.iter().map(|v| v.abs2()).sum();
        let rhsf: f64 = N as f64 * x.iter().map(|v| v * v).sum::<f64>();
        let errf = (lhsf - rhsf).abs() / rhsf.max(1.0);
        if errf > dft_max_err {
            dft_max_err = errf;
        }

        let m = measures(t, &tw);
        let r = best[t as usize];
        buckets[r as usize].add(&m);
        cv.add(r, m.variance);
        cl.add(r, m.l1_ratio);
        ck.add(r, m.kurtosis);
        cw.add(r, m.max_weight);
    }

    println!("max relative Parseval error, Walsh  ({} fns): {:.3e}", NTAB, walsh_max_err);
    println!("max relative Parseval error, DFT 0/1 ({} fns): {:.3e}", NTAB, dft_max_err);

    println!("\nspectral measures by circuit size R (means over all 65536 functions):");
    println!(" R | count |    V    | L1/sqrtE |    K    |  Wmax");
    for (r, b) in buckets.iter().enumerate() {
        if b.count == 0 {
            continue;
        }
        let (v, l1, k, w) = b.means();
        println!(
            "{:2} | {:5} | {:.4} |  {:.4}  | {:.4} | {:.4}",
            r, b.count, v, l1, k, w
        );
    }

    println!("\nPearson correlation with circuit size R:");
    println!("  V      : {:+.4}", cv.pearson());
    println!("  L1/sqrtE: {:+.4}", cl.pearson());
    println!("  K      : {:+.4}", ck.pearson());
    println!("  Wmax   : {:+.4}", cw.pearson());

    println!("\nhighlighted functions (top-3 frequencies by |X_k|):");
    highlight("parity4", parity, &best, &tw);
    highlight("majority4", majority, &best, &tw);
    highlight("hardest", hard, &best, &tw);

    println!("\ntotal elapsed: {:.2?}", started.elapsed());
}
