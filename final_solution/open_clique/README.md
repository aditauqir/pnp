# 3-SAT to CLIQUE

This Rust helper makes one graph vertex for each literal in each clause. It joins two vertices when they come from different clauses and their literals do not conflict. The requested clique size is the number of clauses.

A satisfying assignment picks one true literal from each clause. Those choices form a clique. A clique of the requested size gives one compatible choice per clause, so the choices can be made true together. Karp's 1972 paper records this reduction.

![3-SAT to CLIQUE reduction](https://kroki.io/mermaid/svg/eNpNjj1PwzAYhHf_iluiTJnYOoD6lUoIgURhsjKY9LViyR_ltd3SJvnvpJGKWO957nRF0Rtv0gJ9mTpyVC5QesqJlS3HsSiEtuHcdooTXt4FlvKh2i8_0FqVI8UGVfWIlXzzhBNxoh8ciWFNommgEVjNwlo-B-PRBndUyXxZuhsRmoPDwWhNTD797Qqs5-ZG7klx20EHnqD5zoSgEc2V4CZrM1vbvg7ZH55Gge0tGC4UB9SyDuyyVTAR0-nmTn0YsPsPP19v-BfDy1bQ)

`proof.lean` checks the choice form of this argument and the clique certificate checks. The Rust search returns a clique or says none was found. It can still try exponentially many choices, so it gives no polynomial-time bound.

Example: `(x1 or x2) and (not x1 or x2)` gives four vertices: `C1:x1`, `C1:x2`, `C2:not x1`, and `C2:x2`. The target size is two. The edges are `C1:x1--C2:x2`, `C1:x2--C2:not x1`, and `C1:x2--C2:x2`.

[A check of a paper claiming a polynomial maximum-clique algorithm](literature_audit.md) found a valid degree tie order where its listed method misses a larger clique. This checks that method only; it does not prove other algorithms cannot work.

The [common-neighborhood route](common_neighborhood_route.md) gives an exact state merge and a family where this merge keeps exponentially many distinct states.

The [degeneracy-order route](degeneracy_order_route.md) is polynomial when graph degeneracy is logarithmic, then shows a complete multipartite family where that search grows exponentially.

The [vertex-cover LP route](lp_vertex_cover_route.md) keeps a `2s`-vertex kernel, but a balanced odd-cycle family retains all `2s` vertices and still needs exact search.

The [Hoffman and theta bounds](hoffman_lex_family.md) stay above the true clique number on an explicit product family.

`schrijver_tensor_certificate.md` checks the stronger theta-prime bound, and `degree4_sos_random_gap.md` records a published average-case gap for degree-4 SOS.
`join_c5_color_search.md` shows the current greedy-color search can still branch exponentially on a complete join of cycles.

Run the search with `cargo run --manifest-path final_solution/Cargo.toml --bin clique-search -- final_solution/open_3sat/example_3sat.cnf`. Check the proof from the repo root with `elan run leanprover/lean4:v4.36.0 lean final_solution/open_clique/proof.lean`.

## Checking versus finding

A certificate lists k vertices. Check that each vertex is valid and distinct, then check every pair for an edge. With constant-time edge lookup, this takes O(k^2) checks. Reading and validating the graph also takes polynomial time. This is why CLIQUE is in NP.

Brute force checks binomial(n, k) candidate groups. For n = 100 and k = 50, there are 100,891,344,545,564,193,334,812,497,256 groups, about 1.01 × 10^29. Checking each group gives O(binomial(n, k) k^2) time; searching all subsets takes O(2^n poly(n)). This shows brute force is exponential. It does not prove every method is exponential; that is the open P versus NP question.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.

Source: Richard M. Karp, “Reducibility Among Combinatorial Problems” (1972), [paper PDF](https://www2.seas.gwu.edu/~simhaweb/champalg/tsp/papers/KarpOriginal.pdf).
