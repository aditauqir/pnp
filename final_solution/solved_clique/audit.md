# Construction checks

## Rust graph

- Each signed DIMACS literal occurrence becomes one vertex.
- The vertex stores its clause number and signed literal.
- Edges only join different clauses.
- A pair is skipped when the literals are opposite signs of the same variable.
- The requested clique size is the number of clauses.
- Literal zero and variables outside the declared range are rejected.
- Clauses with more than three literals are rejected.

## Why the answers match

If the formula is satisfiable, choose one true occurrence in each clause. No two chosen literals conflict, so every pair has an edge and the chosen vertices form a target clique.

If a target clique exists, it has one vertex per clause: there are as many clauses as the target size, and a clause has no internal edges. Every chosen pair is compatible, so set each mentioned variable to its chosen value. Any unmentioned variable can be false. This satisfies all clauses.

## Size and proof limit

With `m` clauses and at most three occurrences per clause, there are at most `3m` vertices. The reduction checks every vertex pair, so it takes `O(m^2)` time and stores at most `O(m^2)` edges. This is a polynomial reduction.

The exact search only extends a clique with later vertices connected to every chosen vertex. It stops when the remaining candidates cannot reach the target size. This pruning is correct, but the search can still take exponential time in the number of graph vertices.

Lean proves the indexed choice statement used above. It does not prove Rust-to-Lean correspondence or a fast algorithm for finding a clique.
