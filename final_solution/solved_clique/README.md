# 3-SAT to CLIQUE

This Rust helper makes one graph vertex for each literal in each clause. It joins two vertices when they come from different clauses and their literals do not conflict. The requested clique size is the number of clauses.

A satisfying assignment picks one true literal from each clause. Those choices form a clique. A clique of the requested size gives one compatible choice per clause, so the choices can be made true together. Karp's 1972 paper records this reduction.

`proof.lean` checks the choice form of this argument. It does not solve CLIQUE fast or prove P = NP. The construction checks at most three literals per clause and makes at most a quadratic number of edges in the number of literal occurrences.

Example: `(x1 or x2) and (not x1 or x2)` gives four vertices: `C1:x1`, `C1:x2`, `C2:not x1`, and `C2:x2`. The target size is two. The edges are `C1:x1--C2:x2`, `C1:x2--C2:not x1`, and `C1:x2--C2:x2`.

Compile the helper with `rustc --crate-type lib reduction.rs`. Check the proof from the repo root with `elan run leanprover/lean4:v4.36.0 lean final_solution/solved_clique/proof.lean`.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.

Source: Richard M. Karp, “Reducibility Among Combinatorial Problems” (1972), [paper PDF](https://www2.seas.gwu.edu/~simhaweb/champalg/tsp/papers/KarpOriginal.pdf).
