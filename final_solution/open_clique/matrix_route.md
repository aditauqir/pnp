# Matrix multiplication route for CLIQUE

Adi (Noor Tauqir) — Copyright (C) 2026. AGPL-3.0.

## Candidate

For the adjacency matrix `A` of an undirected graph, `(A^k)[v,v]` counts length-`k` closed walks that start and end at `v`. It is tempting to answer YES for a `k`-clique when `trace(A^k) > 0`. A clique does give such walks, but the converse fails: a walk can repeat vertices and can use a cycle without containing a clique.

## Exact counterexample checked

The external Rust helper at `/Users/aditauqir/Code/pnp-check/matrix_clique_attack/main.rs` multiplies small adjacency matrices and separately checks all vertex subsets for a `k`-clique. It produced:

| Graph | k | `trace(A^k)` | k-clique? |
|---|---:|---:|---|
| cycle `C4` | 4 | 32 | no |
| complete graph `K4` | 4 | 84 | yes |
| cycle `C5` | 5 | 10 | no |
| complete graph `K3` | 3 | 6 | yes |

So the trace test gives a false YES on `C4` and `C5`. For `k=3`, a positive trace does detect a triangle in a simple loopless graph: every closed walk of length three is a triangle. That is a fixed-size case; it does not generalize to variable `k`.

Lean checks the exact `C4` facts in [`matrix_route.lean`](matrix_route.lean): its adjacency matrix has 32 closed walks of length four, while the two missing diagonals prevent a four-clique.

## What the 9/4 result changes

The cited OpenAI preprint states that square matrix multiplication has exponent `9/4` over every field. This is a matrix multiplication result, not a CLIQUE algorithm. Repeated squaring can therefore speed up computing `A^k`, but the `C4` counterexample shows that a faster trace computation still answers the wrong question for `k ≥ 4`.

A separate 2026 `k`-Clique paper gives a weighted `k`-clique counting algorithm in `n^((ω/3 − c)k)` time for a positive constant `c`. Substituting `ω = 9/4` changes the exponent to `(3/4 − c)k`. The factor `k` remains. This is polynomial for each fixed `k`, but not a polynomial bound for general input where `k` can grow with `n`.

## Next useful variant

To make matrix multiplication exact for general CLIQUE, the computation must enforce that all selected vertices are distinct and that every pair among them has an edge. A walk matrix power enforces neither condition. Vertex labels or color coding can enforce distinctness, but the direct state tracks subsets/colors and grows exponentially in `k`; the published `k`-clique bound still has a `k`-dependent exponent.

The next attempt should look for a polynomial-size representation of the all-pairs condition that avoids enumerating vertex subsets or color assignments, then prove a polynomial bound in the graph's input bits. This attack finds no such representation. It is a concrete failure of the trace-of-powers candidate, not a lower bound against other matrix methods and not a solution of CLIQUE.

## Checks and sources

- `rustc -O /Users/aditauqir/Code/pnp-check/matrix_clique_attack/main.rs -o /Users/aditauqir/Code/pnp-check/matrix_clique_attack/matrix-check`
- `/Users/aditauqir/Code/pnp-check/matrix_clique_attack/matrix-check`
- `lean final_solution/open_clique/matrix_route.lean` — passed with Lean 4.36.0.
- OpenAI, [*The matrix multiplication exponent is nine fourths*](https://github.com/openai/math/blob/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/paper.pdf).
- Vassilevska Williams and Zamir, [*The k-Clique hypothesis is dead, for good*](https://arxiv.org/abs/2611.09764).
