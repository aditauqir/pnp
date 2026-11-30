# New route tests: LP core and generating functions

Status: both routes give useful structure, but neither currently gives an exact polynomial-time algorithm for binary inputs. This note is separate from the knapsack milestone files.

## Fractional LP bound and core

Relax each yes/no item choice `x_i ∈ {0,1}` to `0 ≤ x_i ≤ 1`. The fractional optimum is an upper bound on the integer optimum. This safely proves `NO` when the upper bound is below target, and proves `YES` when an integer subset reaches target. The remaining case is when the fractional bound reaches target but no integer subset does.

Lean checks this gap in [lp_gap.lean](lp_gap.lean): with weights and values `[4, 5, 6]`, capacity and target `7`, taking fractional amounts `(0, 1/5, 1)` reaches weight and value `7`. No 0/1 choice fits and reaches target; the best integer value is `6`. All items have equal value/weight ratio, so the fractional ranking itself gives no useful order. The Lean file proves this example only; it does not formalize a general LP solver.

LP-based core algorithms are useful in practice. Balas and Zemel describe using the LP solution to approximate the hard core, say the core is usually small in their generated tests, and also identify hard instances. “Usually small” gives no worst-case polynomial bound on the number of core variables. [Balas and Zemel, 1980](https://pubsonline.informs.org/doi/10.1287/opre.28.5.1130).

**Blocker:** to turn this into a general exact algorithm, one needs a deterministic polynomial bound on the unresolved core or a compact exact solver for it. The 3-item example proves that the LP bound alone cannot decide the threshold. A hypothetical general core bound would need to survive the subset-sum special case, where `value_i = weight_i` and `target = capacity`.

## Generating-function coefficient query

For subset sum, encode all choices by

`F(x) = ∏ᵢ (1 + x^(weightᵢ))`.

The target is reachable exactly when the coefficient of `x^target` is nonzero. This gives a compact factored expression, but the known FFT route computes target-bounded coefficients in time depending on the numeric target. Jin and Wu give a randomized `O~(n + T)` algorithm for target `T`, with one-sided error; `T` can be exponential in its binary encoding. [Jin and Wu, 2018](https://arxiv.org/abs/1807.11597). Bringmann’s near-linear algorithm has the same pseudo-polynomial dependence. [Bringmann, 2017](https://arxiv.org/abs/1610.04712).

I tested explicit support expansion in an external Rust helper at `/tmp/pnp-knapsack/gen_poly.rs`. For weights `1, 2, 4, …, 2^(n−1)`, it found `2^n` distinct exponents and maximum exponent `2^n−1`; the count reached 2,097,152 terms at `n = 21`. The identity is `∏ᵢ(1 + x^(2^i)) = 1 + x + … + x^(2^n−1)`. This rules out a polynomial bound for an implementation that explicitly stores every monomial, but not for a more compressed coefficient-query algorithm.

Modular compression also needs care. For weights `[60, 43, 45]` and target `100`, no subset sums to `100`. Yet independent residue tests both pass: `60 + 43 = 103 ≡ 100 (mod 3)`, and `60 + 45 = 105 ≡ 100 (mod 5)`. The witnesses differ, so per-modulus yes/no answers lose the link to one common subset. [modular_residue_gap.lean](modular_residue_gap.lean) proves this finite example; an external Rust check confirms it. Jointly tracking residues avoids that loss, but its state space is the product of the moduli. Taking that product above the total possible sum prevents wraparound, but direct convolution then has a numeric-range-sized state space. Jin and Wu's method likewise depends on the target-sized coefficient range.

**Next proof obligation:** find a deterministic way to query one coefficient of the factored subset polynomial in polynomial time in `n` and the weight bit lengths, without expanding the support or doing a numeric-range convolution. I have no such method. The explicit expansion and small-modulus collision checks block those particular representations only.

## Result

The LP route narrows work to an integer core but has no proved polynomial core size. The algebraic route gives a compact formula but known coefficient algorithms still depend on the numeric target, and direct expansion can have exponentially many terms. Knapsack stays open; neither test is evidence that a general polynomial algorithm is impossible.
