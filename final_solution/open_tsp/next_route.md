# Next TSP route: balanced meet-in-the-middle

## The theorem this route would need

Input is a complete symmetric cost matrix with binary-encoded nonnegative costs and a bound `B`. A polynomial worst-case decision algorithm for this TSP would decide Hamiltonian Cycle: for an undirected graph `G`, set `c(i,j)=1` on edges of `G`, `c(i,j)=2` on nonedges, and set `B=n`. A tour costs at most `n` exactly when every tour edge belongs to `G`. Since Hamiltonian Cycle is NP-complete, proving a polynomial bound for this route would give `P=NP`.

## Exact split

Fix city 0 and put `m=n-1`. For every subset `S` of the other cities and endpoint `x∈S`, let `D[S,x]` be the cheapest path from 0 to `x` that visits exactly `S`.

Choose `k=floor(m/2)` and `q=m-k`. Cut a tour after its first `k` nonzero cities. If that half visits `S` and ends at `x`, the other half visits the complement `T` and starts at `y`. Symmetry lets us reverse the second half, so the full tour cost is

`D[S,x] + c(x,y) + D[T,y]`.

Taking the minimum over all `|S|=k`, `x∈S`, and `y∈T` is exact. Every tour has such a cut, and every joined pair of disjoint paths gives a full tour. `meet_in_middle.rs` computes the needed Held–Karp layers only through `q`, then joins complementary masks.

## Cost with binary weights

The path recurrence is `D[{v},v]=c(0,v)` and

`D[S,x] = min over z∈S\{x} of (D[S\{x},z] + c(z,x))`.

The number of transition candidates is `Σ(s=2..q) s(s−1)·C(m,s)`, at most `m²·2^m`. The join checks `C(m,k)·k·q` endpoint pairs. For balanced `k`, this is `Θ(m^(3/2)·2^m)` pairs, so the DP dominates.

If each edge cost has at most `b` bits, a path sum has `Bcost=b+ceil(log₂ n)+O(1)` bits. Each add and compare costs `O(Bcost)` bit operations. A subset key has `m` bits; handling it directly costs `O(m)` bit operations. The total is therefore `O(n²·2^n·(n+Bcost))` bit operations, plus input reading. This is exponential in `n` and in the dense input length; binary weights do not remove the subset enumeration.

Layering lowers memory. The code keeps the preceding layer and the two layers needed for joining. The largest layer has `O(m·C(m,ceil(m/2))) = O(√n·2^n)` path entries. Including each mask and path cost, the storage is `O(√n·2^n·(n+Bcost))` bits, ignoring hash-table overhead. This is a space improvement over storing every Held–Karp state; the time bound stays exponential.

## Checks

`meet_in_middle.rs` compiled with Rust. An external harness compared it with Held–Karp on all 1,096 symmetric 1/2-cost complete graphs for `n=3..5`, and on 100 deterministic symmetric weighted `n=6` cases. It matched the optimum and both decisions at `B=opt` and `B=opt−1`. The prototype uses `u64` masks and therefore caps `n` at 63; this is an implementation limit, not a polynomial-time result. Build it with `rustc --edition=2024 -O meet_in_middle.rs -o tsp-mitm` and give it the same `n B` plus symmetric matrix input as `solution.rs`.

`state_compression.lean` passes Lean 4. It checks a five-city counterexample to merging states by only `(visited_count,last_city)`. Two states share that key; the one with prefix cost 10 has a completion of 3, while the retained lower-prefix state has prefix cost 2 and completion 106. The former gives a 13-cost tour; the latter gives 108. The subset identity is needed to retain which cities remain.

## What failed and next attack

This split is an exact way to reduce stored layers, not a polynomial solver. It still checks roughly half of the `2^(n-1)` subsets and has worst-case bit time `O(n²·2^n·(n+Bcost))`. The Lean witness rules out only the simple `(count,last)` merge; it is not a lower bound against every possible compression.

Next, test whether the path-cost table has a smaller exact representation for arbitrary binary edge matrices. One concrete direction is to compare the min-plus rank of the complementary-path cost table on generated instances, then look for a proof that a bounded-rank representation suffices for all matrices. No such bound is established here. This folder stays open.
