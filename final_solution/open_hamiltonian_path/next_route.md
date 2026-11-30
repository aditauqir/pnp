# Next route attempt

## 1. Matching and determinants

A tempting test is to choose one incoming and one outgoing edge at each vertex. That is a cycle cover. A Hamiltonian path needs one connected chain, so the degree test alone leaves a gap. A determinant of a weighted adjacency matrix can detect a directed cycle cover: its terms are permutations. It does not label how many cycles a permutation has.

The probe first builds two separate triangles. Its selected arcs give every vertex one incoming and outgoing edge, and its adjacency determinant is nonzero. Yet there is no path through all six vertices because no edge crosses between the triangles. Lean checks this cycle cover and proves that no edge path can span the two halves.

The Rust probe also checks a connected 12-vertex graph: a central triangle with three triangle leaves, each joined by one bridge. Four separate triangle cycles give a cycle cover, but no Hamiltonian path exists. Each leaf block needs a path endpoint because its only bridge cannot be crossed twice; three leaves need three endpoints, while one path has two. So connectivity plus a cycle cover is still too weak. The Lean proof covers the disconnected six-vertex example, not this second argument.

Just adding subset cuts has up to `2^n - 2` possible vertex sides and no polynomial iteration proof here.

## 2. Separator pairing

For a graph split by a boundary of `k` vertices, a dynamic program can remember which boundary vertices are used and how partial path ends are paired. Used-boundary sets alone have `2^k` possibilities; pairings add more states. This is useful on graphs with small separators. General graphs can have `k` proportional to `n`, so this route is exponential without a new compression theorem.

## Result

Neither route gives an all-graph polynomial bit-operation bound. I have not proved P = NP. The exact subset search remains the only full solver in this folder, and it is exponential. The new code and Lean facts record why these two simple replacements do not close the gap.
