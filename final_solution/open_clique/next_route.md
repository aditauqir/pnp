# Color coding and complement constraints

I tested exact routes that might help with general CLIQUE. None gives a polynomial worst-case solver.

## Color coding

A deterministic perfect-hash family can have size `e^k k^(O(log k)) log n` and contains a map that gives distinct colors to every chosen `k`-set ([Naor, Schulman, Srinivasan](https://www.wisdom.weizmann.ac.il/~naor/PAPERS/splitters.pdf)). This makes every actual `k`-clique colorful under some map. For `n=2k`, one map with color-class sizes `s_i` is injective on exactly `s_1⋯s_k ≤ 2^k` of the `C(2k,k)` subsets. So any family covering all subsets needs at least `C(2k,k)/2^k ≥ 2^k/(2k+1)` maps. This rules out polynomial-size families in this range, for this method.

Given one chosen vertex of each color, checking all `k(k−1)/2` pairs is polynomial. Finding that choice still contains CLIQUE: make `k` copies of every original vertex, one per color, and join copies in different colors only when their originals are distinct and adjacent. A colorful `k`-clique in this graph exists exactly when the original graph has a `k`-clique. The Lean file [`clique_partition.lean`](clique_partition.lean) checks this witness translation. Thus the all-pairs check is easy after the hard choice has been found.

A tempting dynamic program stores a color subset and a last vertex, then adds a neighbor of a new color. That checks for a colorful path, not a clique: it only checks consecutive edges. Lean proves the counterexample in [`color_coding_core.lean`](color_coding_core.lean). In the 3-vertex star with edges `(0,1)` and `(0,2)`, the path `1-0-2` uses three distinct colors, but there is no 3-clique. An external Rust probe found this false positive at `n=3`, `k=3`, colors `[2,1,0]`.

To make this dynamic program correct, an extension must be adjacent to every previously selected vertex. Storing only the last vertex loses that information. Keeping all partial vertex sets gives `sum_{j=0}^k binomial(n,j)` states; this is exponential when `k` is a fixed fraction of `n`. Color coding gives exact `2^(O(k)) poly(n)` algorithms for patterns with a suitable dynamic program, but no such polynomial-per-coloring clique routine came from this attempt.

## Complement and vertex cover

A set is a clique in `G` exactly when it is an independent set in `G`'s complement. Its complement is then a vertex cover of `G`'s complement. Lean checks this predicate-level equivalence in [`color_coding_core.lean`](color_coding_core.lean); the size relation is `|cover| = n - |clique|`.

For target size `k`, a basic exact vertex-cover search branches on an uncovered edge and includes one endpoint. With budget `s=n-k`, it takes at most `O(2^s n²)` bit operations using an adjacency matrix. This is useful when `n-k` is small. The color-coding bound would be useful when `k` is small, if its clique subroutine were solved. Taking the better parameter bound still leaves `k≈n/2` exponential.

One hard family for the simple cover search has `n=2m` vertices. Let `G` be complete multipartite with `m-3` parts of size 2 and two parts of size 3. Its maximum clique is `m-1`, below target `k=m`. The complement has `m-3` disjoint edges and two disjoint triangles; its minimum cover has size `m+1`, above budget `n-k=m`. If the branch rule processes the disjoint edges first, their endpoint choices alone create `2^(m-3)` branches before the remaining triangle covers fail. The dense input has `L=Θ(n²)` bits, so this branch count is `2^{Θ(√L)}`, superpolynomial in input length. This witnesses exponential behavior of this branch rule, not a lower bound for every CLIQUE algorithm.

## Clique polynomial recurrence

Another exact encoding is `P_G(z)=Σ z^|S|`, summed over all cliques `S`. Its degree is the maximum clique size. For any vertex `v`, splitting cliques by whether they contain `v` gives `P_G=P_(G-v)+zP_(G[N(v)])`. A Rust check matched this recurrence against direct enumeration on all 1,099 graphs through five vertices.

Memoizing induced vertex sets does not give a polynomial bound. For `n=2r`, take a clique `A={a_i}` and an independent set `B={b_i}`; connect every pair in `A` and connect `a_i` to every `b_j` except `b_i`. Always branch on the least remaining vertex in `A`. After processing the first `j` vertices of `A`, every subset of `{b_1,…,b_j}` can be absent, according to which `a_i` branches included. These are `2^j` distinct memo states. Thus the recurrence visits at least `2^r` states on this family. With adjacency-matrix input length `L=Θ(n²)`, this is `2^{Θ(√L)}` states. This is a bound on this recurrence, not on all exact algorithms.

The recurrence stores up to `n+1` coefficients, each at most `2^n`, so the straightforward bit cost is `O(2^n poly(n))`. The external Rust check covered every graph only through `n=5`; the separate family counter observed `2^(r+1)-1` states for sampled `r=4,6,…,18`. The hard-family bound follows from the distinct states above, not from the small graph test.

## SAT-to-CLIQUE obligation

For a 3-CNF formula with `m` clauses, make one graph vertex for each literal occurrence. Join two vertices exactly when they come from different clauses and their literals do not contradict. Ask for a clique of size `m`. A satisfying assignment gives one true literal per clause and hence an `m`-clique. An `m`-clique must choose one occurrence from every clause, with no contradictory pair, so those choices extend to a satisfying assignment. The graph has at most `3m` vertices and can be built in `O(m²)` time. Therefore a complete exact deterministic CLIQUE solver with polynomial bit cost in every graph's encoding length would give a polynomial 3SAT solver and prove `P=NP`. None of the methods here meets that obligation.

## Next target

The missing step is still an exact general solver with a polynomial bit-cost bound. The coloring family has exponentially many maps when `k` grows, and the polynomial recurrence has exponentially many states on its stated family. Next, try compressing common-neighbor constraints without storing each induced vertex subset, then prove a polynomial bound for every input. CLIQUE remains open.
