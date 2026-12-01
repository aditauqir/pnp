# Exact coefficient packing test

This is a new route experiment in separate files. It does not change the committed knapsack implementation.

## Exact method

For subset sum, let `P(x) = ∏ᵢ(1 + x^{aᵢ})`. The coefficient `c_j` counts subsets summing to `j`, so the answer is YES exactly when `c_T > 0`.

Choose base `B = 2^n + 1`. Since there are only `2^n` subsets, every coefficient satisfies `0 ≤ c_j ≤ 2^n < B`. Therefore evaluating at `B` packs the coefficients as base-`B` digits without carries:

`N = P(B) = Σⱼ cⱼ Bʲ`, and `c_T = floor(N / B^T) mod B`.

This is exact. One implementation can compute the subset coefficients by descending DP in `O(nS)` arithmetic updates and `O(S)` stored digits, where `S = Σaᵢ`. Coefficients need at most `n+1` bits, so ordinary binary addition gives an `O(n²S)` bit-operation bound and `O(nS)` bits of table storage. Since `S ≤ n·2^b` for maximum item bit length `b`, this is still exponential in `b` in the worst case. Another implementation can multiply the factors as big integers. That second form has an output-size cost: the encoded integer can itself have `Θ(S log B) = Θ(nS)` bits. Keeping only coefficients through `T` changes `S` to `T`, still a numeric target bound. FFT methods also keep numeric-target dependence; for example, Jin and Wu give a randomized `O~(n+T)` subset-sum coefficient algorithm. [Jin and Wu, 2018](https://arxiv.org/abs/1807.11597).

The Lean file [generating_function_pack.lean](generating_function_pack.lean) proves that a digit below the base is recovered by remainder, that the packed product is at least `B^(sum weights)`, and that the powers-of-two family forces the stated exponential bit lower bound.

## Test family

Take weights `1, 2, 4, …, 2^(n−1)` and target `T = 2^n−1`. Then every sum from `0` through `T` occurs once, so

`P(x) = 1 + x + x² + … + x^T`.

The input has `Σ(i+1) = Θ(n²)` weight bits, plus an `n`-bit target. Yet the explicit coefficient table has `T+1 = 2^n` entries and takes `Θ(n2^n)` bit operations under the general coefficient-width bound. With `B=2^n+1`, the packed scalar contains a term `B^T`; since `B ≥ 2^n`, it is at least `2^(nT)`, and so has at least `nT+1 = Θ(n2^n)` binary bits. This method’s representation is exponential in the binary input length even on this easy YES family.

The Rust helper `probes/legacy/pnp-knapsack/generating_function_pack.rs` checked the coefficients and digit bounds for `[3,5,8]` (target 8 has coefficient 2) and for powers-of-two instances through `n=20`. At `n=20`, it had 1,048,576 base digits and a proved scalar-size lower bound of 20,971,501 bits. The helper stores the coefficient digits, not the enormous binary scalar.

## What this rules out

This rules out polynomial complexity for explicitly storing all coefficients or materializing `P(B)` as a binary integer on the tested family. It does not rule out a compressed exact query for one coefficient that avoids both representations.

## Interval-list compression probe

A second candidate stores reachable sums as maximal integer intervals and shifts/merges them after each item. Use weights `[1, 3, 4, 8, ..., 2^(n-1)]`; after the first two, each new weight equals the sum of all earlier weights. The total is `2^n`. If `I_n` is the number of intervals, the old support and its shifted copy meet at their shared endpoint, so `I_2 = 2` and `I_n = 2 I_(n-1) - 1`. Thus `I_n = 2^(n-2) + 1`, while the encoded weights use `Θ(n²)` bits. An explicit interval list is superpolynomial in that input length.

This family is still easy: descending greedy is exact, since every weight after 3 equals the total of all earlier weights, and `[1,3]` is checked directly. The Rust probe `probes/legacy/knapsack_interval_probe.rs` built both the exact support and the interval list through `n=20`; counts matched, and greedy matched brute force for every target. This only rejects an explicit interval-list bound. It is not a hardness result and does not reject other compressed forms.

## Next candidate: split the product

Write `P(x)=P_L(x)P_R(x)` for two item halves. Enumerate the exponents and coefficients in each half, sort one side, and pair complementary sums to `T`. This is exact and its time depends on `2^(n/2)` and the input bit lengths, not on `S`. A Rust check in `probes/legacy/pnp-knapsack/gf_mitm.rs` on the same powers-of-two family at `n=20` found the target coefficient using two lists of 1,024 sums each, compared with 1,048,576 coefficient positions in the direct table. But the method remains exponential in `n`: for `n=Θ(√L)` and `Θ(n)`-bit weights, the input length is `L=Θ(n²)` while the half-list size is `2^{Θ(√L)}`. It is useful when item count is small; it does not give a polynomial binary-input bound.

The next unsolved candidate is a deterministic coefficient query that compresses both the packed base digits and the half-subset lists, with a size bound polynomial in `n` and all bit lengths. I have not found such a representation. Knapsack remains open.
