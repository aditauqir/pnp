<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# RSA semiprimes as SAT benchmarks

## Question

Can balanced semiprimes give a clean unique-witness benchmark for the SAT solver, and does the current route solve larger multiplier CNFs?

## Encoding

[`rsa_factor_cnf.rs`](../open_3sat/rsa_factor_cnf.rs) makes a 3-CNF with clauses of at most three literals for `N = p*q`. The inputs are two `b`-bit factors. A shift-add multiplier constrains the product bits; every AND, OR, and XOR gate is encoded by clauses equivalent to its gate equation. The formula also requires `p ≥ 2`, `q ≥ 2`, and `p < q`.

The generator uses fixed distinct `b`-bit primes for the four listed sizes. For their product, the only factor pairs within the `b`-bit range are `(p,q)` and `(q,p)`. The order clause keeps one. Since each gate output is fixed by its inputs, the generated formula has exactly one satisfying assignment. All eight selected primes passed `openssl prime -checks 64`; that command is a probable-prime cross-check. The source fixes the benchmark pairs rather than implementing primality testing.

This makes the modular-count idea exact on these instances: modulo any prime greater than one, the count is `1` for these SAT cases. It does not give a method to compute that residue for general inputs. Valiant–Vazirani hashing gives a randomized reduction from SAT to the zero-or-one-solution promise; a polynomial modular counter would therefore give SAT in RP. It would not by itself give deterministic P=NP. Their paper lists deterministic reductions to UniqueSAT as an open problem: [Valiant and Vazirani, 1986](https://ics.uci.edu/~vazirani/ValVaz.pdf).

## Runs

The generator and solver ran from `/Users/aditauqir/Code/pnp-rsa-benchmark`; binaries and DIMACS outputs stayed outside the repository. The SAT solver was the release `sat-dpll` binary. The `b=16/32/64` runs had a 30-second timeout.

| Factor bits `b` | `p` | `q` | CNF variables | CNF clauses | Solver result |
|---:|---:|---:|---:|---:|---|
| 4 | 11 | 13 | 165 | 535 | SAT in 30.76 s; 0 DPLL nodes |
| 16 | 32771 | 32779 | 2,781 | 9,271 | Timed out at 30 s |
| 32 | 2147483659 | 2147483693 | 11,197 | 37,495 | Timed out at 30 s |
| 64 | 9223372036854775837 | 9223372036854775907 | 44,925 | 150,775 | Timed out at 30 s |

An external Rust checker validated every clause in the generator's planted models at `b=4,16,32,64`, then decoded each model and checked the product. It also checked the `b=4` model returned by `sat-dpll`. The solver's reported node count excludes work in its prepasses, so zero nodes does not mean the whole run was fast. The timed-out rows have no SAT/UNSAT conclusion from the solver.

Reproduce from the repository root, keeping generated test files outside it:

```sh
mkdir -p ~/Code/pnp-rsa-benchmark
rustc --edition=2024 -D warnings final_solution/open_3sat/rsa_factor_cnf.rs -o ~/Code/pnp-rsa-benchmark/rsa_factor_cnf
~/Code/pnp-rsa-benchmark/rsa_factor_cnf 16 ~/Code/pnp-rsa-benchmark/factor_16.cnf
CARGO_TARGET_DIR=~/Code/pnp-rsa-benchmark/target cargo build --release --manifest-path final_solution/Cargo.toml --bin sat-dpll
timeout 30s ~/Code/pnp-rsa-benchmark/target/release/sat-dpll ~/Code/pnp-rsa-benchmark/factor_16.cnf
```

## Limit

This is a unique-factor benchmark and a way to falsify a claimed general SAT solver. It is not an NP-hardness reduction from factoring, a factorization algorithm, a polynomial modular counter, or a P=NP proof. The `b=16/32/64` timeouts show only that this solver configuration did not finish within the chosen limit.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
