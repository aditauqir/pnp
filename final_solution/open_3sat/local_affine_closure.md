# Local affine closure

Status: an exact SAT prepass extension. It does not decide every 3-CNF and does not prove `P = NP`.

For each set `S` of one, two, or three active variables, the code takes every clause whose variables are all in `S`. It checks the at most eight assignments to `S`, then lists every XOR equation true on all assignments that pass those clauses. Each listed equation follows from the input clauses, so adding it to the global GF(2) system is sound. The input clauses stay in place: an affine hull can contain assignments that the local clauses reject.

The example has six 3-clauses that forbid assignment masks 2 through 7. Masks 0 and 1 remain, so the local relation implies `x1 = 0` and `x2 = 0`. The existing extractor looks for a full even or odd parity class of four forbidden masks. This example has only three of each, so that rule finds no equation.

Let `v` be the number of active variables and `m` the clause count. There are `O(v^3)` scopes. Each scope checks at most eight assignments against the clauses and tests at most 14 nontrivial equations. The word-operation cost is `O(v^3 m + v^3 log(v+1))`. If active variable IDs use at most `B` bits, the bit cost is `O((v^3 m + v^3 log(v+1)) B)` and the output uses `O(v^3 B)` bits. These bounds use the explicit 3-CNF encoding.

`local_affine_closure.lean` proves that every emitted equation is sound for an arbitrary local relation and that every valid equation is included in the enumerated list. Lean reports only `propext` and `Quot.sound`. The Rust checks all 256 relations on three bits, represented by their canonical 3-CNFs. Both checks are finite or local; neither bounds a complete SAT solver.

Run the checks outside the repository:

```sh
cp final_solution/open_3sat/local_affine_closure.rs /tmp/local_affine_closure.rs
rustc --edition=2024 --test -D warnings -O /tmp/local_affine_closure.rs -o /tmp/local_affine_closure
/tmp/local_affine_closure
cp final_solution/open_3sat/local_affine_closure.lean /tmp/local_affine_closure.lean
lean -DwarningAsError=true /tmp/local_affine_closure.lean
```

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
