# A* with a fractional-knapsack bound

This is a separate route experiment. It tests the user-requested best-first search idea; it does not change the knapsack solver files.

## State and bound

A state is `(i, w, v)`: the first `i` items have been decided, with current weight `w` and value `v`. A take edge is allowed only if the new weight stays within capacity; a skip edge always exists. The priority is the largest admissible upper bound on value. Stop with `NO` only after every state with bound at least the target has been exhausted. This is the same best-bound principle used in classical knapsack branch-and-bound; Kolesar describes selecting the open node with the highest bound and bounding it with fractional items. [Kolesar, 1967](https://business.columbia.edu/sites/default/files-efs/pubfiles/4407/kolesar_branch_bound.pdf).

For general items, the bound is `v + fractional_optimum(remaining items, capacity − w)`. It is admissible because every 0/1 completion is also allowed by the fractional relaxation. If every remaining item has `value = weight`, this simplifies exactly to

`UB = v + min(capacity − w, sum(remaining weights))`.

The Lean file [astar_relaxation.lean](astar_relaxation.lean) proves the equal-density bound never underestimates any fitting integer completion. It also checks a 4-item-prefix instance and the small residue gadget. It does not prove a general fractional-knapsack implementation or the A* queue code.

## Adversarial family

For integer `k ≥ 3`, let `M = 2^k`. Put these items in the decision order, with each value equal to its weight:

- Heavy prefix: `2M, 4M, 8M, …, 2^k M`.
- Small suffix: `1, 2, 4, …, M/2`.

Set capacity and target to `T = 2^k M + M`. Every item fits alone, and the gcd of all weights is 1 because the suffix contains weight 1. The small suffix sums to `M − 1`; the heavy prefix sums are multiples of `2M`. Therefore every subset sum has the form `2M·a + r`, with `0 ≤ r < M`, but `T` has remainder `M` modulo `2M`. No subset reaches `T`. Since value equals weight and the capacity also equals `T`, the decision answer is `NO`.

At every decision prefix of the first `k−2` heavy items, the remaining total weight exceeds `T`, so the fractional bound is exactly `T`, regardless of the prefix choices. After the first `k−1` heavy items, the remaining total is `T−1`; every nonempty heavy prefix has weight at least `2M`, so its residual capacity is at most `T−2M` and its bound remains `T`. Only the all-skip prefix at this depth is pruned. Each prefix sum is unique because the heavy weights are distinct binary powers times `2M`.

Thus this fixed-order A* search expands exactly `2^k − 2` distinct heavy-prefix states before the last heavy item is considered; subsequent states have bound below `T`. The input has `2k` items and `Θ(k²)` total binary bits, while the expansions grow as `2^k`. This is superpolynomial in the binary input length for this A* ordering and bound.

The suffix also defeats two cheap checks on these states. Its gcd is 1, and its subset sums cover every integer from 0 through `M−1`; so for every modulus `q ≤ M`, the remaining suffix alone can match any desired residue modulo `q`. Lean checks this residue fact for `M = 16`. This does not defeat a joint exact residue state whose modulus product is large, but that state count grows with the numeric range.

## Test results

An external Rust best-first search at `/tmp/pnp-knapsack/astar_relaxation.rs` used the state `(i,w)`, since `v=w` for these items. It used the exact equal-density bound above, deduplicated identical states, and exhausted the queue on `NO` instances. It expanded exactly `2^k−2` states for each tested `k` from 3 through 20: 6 at `k=3`, 254 at `k=8`, 65,534 at `k=16`, and 1,048,574 at `k=20`. At `k=20`, the input has 40 items and a 41-bit target. Maximum open-list size was 524,287.

The helper also called the existing Rust `solve` on `k=3` through `8`; it returned `NO` for each. Their common weight gcd is 1, so the solver's gcd preprocessing does not collapse this family. Its numeric capacity table remains an exact fallback, with a bound depending on `T`.

## Result

The fractional upper bound is correct but weak on these no-instances. Even adding gcd and separate small-modulus reachability tests leaves exponentially many A* states in the stated decision order. This disproves a polynomial worst-case state bound for this particular best-bound scheme; it does not rule out a different admissible relaxation, item ordering, or exact algorithm. Knapsack remains open.
