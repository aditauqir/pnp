<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Nullspace scale probe

## Probe

The base formula has `k` clauses `(xᵢ ∨ yᵢ)`, hence `3^k` models. The Rust probe adds `ceil(log₂(3^k))` random dense homogeneous parity rows. It row-reduces the matrix, enumerates its `2^f` kernel vectors, and keeps a matrix with exactly one base model, where `f = 2k − rank(H)`. It then writes the hash as 3-CNF and checks the planted model against every clause.

This avoids scanning all `3^k` base assignments, but it still scans `2^f`; it is a benchmark generator, not a SAT algorithm.

## Results

| Pairs `k` | Base models `3^k` | Rows | Nullity `f` | Kernel vectors | CNF vars | Clauses |
|---:|---:|---:|---:|---:|---:|---:|
| 20 | 3,486,784,401 | 32 | 8 | 256 | 641 | 2,456 |
| 24 | 282,429,536,481 | 39 | 9 | 512 | 918 | 3,543 |
| 28 | 22,876,792,454,961 | 45 | 11 | 2,048 | 1,277 | 4,957 |
| 32 | 1,853,020,188,851,841 | 51 | 13 | 8,192 | 1,615 | 6,287 |
| 36 | 150,094,635,296,999,121 | 58 | 14 | 16,384 | 2,096 | 8,190 |
| 40 | 12,157,665,459,056,928,801 | 64 | 16 | 65,536 | 2,626 | 10,288 |
| 44 | 984,770,902,183,611,232,881 | 70 | 18 | 262,144 | 3,107 | 12,190 |

The current release `sat-dpll` solved the generated `k=20` through `k=40` instances with zero DPLL decisions. The affine prepass returned `Unsupported` at `k=44`; the full solver then used one CPU core for more than 90 seconds and was stopped. That is one seeded run, not a lower bound.

## Exact scaling and what it says

For full-rank hashes with `r = ceil(k log₂ 3)` rows, `f = 2k − r`. The exact candidate count is `4^k / 2^ceil(k log₂ 3)`. Its exponential rate is exactly `2 − log₂ 3 ≈ 0.415037` in the exponent, so the count is within a factor of two of `(4/3)^k`. At `k=16`, `r=26`, `f=6`, and the count is **64**, while `(4/3)^16 ≈ 100` is the smooth estimate before the ceiling.

I also rebuilt and reran the signed-base sweep (`n=12`, `m=32`, 136 base models, 8 rows). In 300 trials, full, quarter, and weight-three rows isolated 99, 38, and 54 times; their mean ranks were 7.91, 7.56, and 7.82, with encoded widths 11, 8, and 8. All 12 emitted CNFs returned SAT with zero DPLL decisions. These are finite measurements for one formula, not an inverse-polynomial guarantee.

In `xor_prepass.rs`, free assignments are enumerated only when `f ≤ floor(log₂(input_measure))`. Otherwise the prepass tries affine 2-SAT and then factor elimination with logarithmic width; if those fail, DPLL takes over. This explains the small zero-decision results and the observed `k=44` crossover. It does not produce a general algorithm or prove P = NP.

## Reproduction

Keep generated CNFs and binaries outside the repository:

```sh
rustc --edition=2024 -D warnings -O final_solution/open_3sat/vv_nullspace_scale_probe.rs -o /tmp/vv-nullspace
/tmp/vv-nullspace 40 /tmp/vv40.cnf
CARGO_TARGET_DIR=/tmp/pnp-target cargo build --release --manifest-path final_solution/Cargo.toml --bin sat-dpll
/tmp/pnp-target/release/sat-dpll /tmp/vv40.cnf
```

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
