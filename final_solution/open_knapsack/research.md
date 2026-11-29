# Exact routes beyond the capacity table

## Search result

No exact deterministic algorithm with polynomial worst-case time in the binary input length emerged from this search. That is a report on this attempt, not proof that none exists. The folder stays open.

## Exact methods and their bounds

- **Gcd scaling (implemented and Lean-checked).** Divide every item weight by their positive gcd `g` and divide capacity by `g` using floor division. Every subset weight is a multiple of `g`, so its feasibility is unchanged. This removes redundant common scale, but gcd can be 1; it does not bound the normalized capacity by the bit length. The Lean theorem `scaling_preserves_decision` proves the transformation.

- **Meet in the middle.** Split the n items in half, list each half's subset sums, sort one list, and search for a compatible pair under the capacity and target. It is exact and independent of the numeric capacity except for arithmetic, but takes about `2^(n/2)` time and space, up to polynomial factors. This helps when n is small and numbers are huge; it is not polynomial for general n. [Horowitz and Sahni, 1974](https://doi.org/10.1145/321812.321823).
- **Pareto-frontier DP.** Keep only partial subsets for which no other subset is both lighter and at least as valuable. This is exact and can be small on many instances, but can have `2^n` states. With item weights and values both equal to powers of two, every subset is nondominated. This rules out a polynomial bound for the method that explicitly stores the whole frontier. It does not rule out a compressed representation.
- **Faster weight-based DP.** Jin gives a deterministic exact algorithm in `O(n + w_max^2 log^4(w_max))`; a 2026 preprint by Vaughn gives a bounded-knapsack algorithm in `O(N + W^2 log^3(W + 2))` arithmetic/comparison operations. Here `w_max` and `W` are numeric maximum item weights. Either can be exponential in its binary bit length, so these bounds are still pseudo-polynomial. Vaughn states an arithmetic/comparison-operation bound; counting bit operations adds factors in the number bit lengths, but does not remove the `W^2` dependence. [Jin](https://arxiv.org/abs/2308.04093), [Vaughn](https://arxiv.org/abs/2609.37449).
- **Approximation.** An FPTAS is polynomial in the input size and `1/epsilon`, but it may return a value below the exact optimum. For integer profits, making its guarantee force the exact optimum on every input needs `epsilon < 1/OPT`. Then `1/epsilon` can be as large as the numeric profit range, which can be exponential in its bit length. The FPTAS does not decide the exact threshold in polynomial worst-case time by itself. [Lawler, 1977](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1977/Archive/ERL-m-77-45.pdf).
- **Random-input exact methods.** Beier and Vöcking analyze an exact Pareto-frontier algorithm with expected polynomial time under specified random input models. This is a deterministic algorithm with an average-case guarantee, not a worst-case guarantee for adversarial inputs. [Paper](https://doi.org/10.1016/j.jcss.2004.04.004), [full text](https://web.stevens.edu/algebraic/Files/SubsetSum/p232-beier.pdf).

## What might still work

The current bottleneck is representing the useful subsets without storing one state per numeric capacity or one state per subset. The powers-of-two example defeats a plain explicit frontier, while the recent faster algorithms still depend on numeric weights. A real route would need an exact compressed representation with a deterministic polynomial-size bound, or a new way to decide the threshold without constructing that representation. I do not have that lemma yet.

Combining capacity DP and meet-in-the-middle does not fix the bound by itself. If there are about `sqrt(L)` items with about `sqrt(L)` bits per weight, where `L` is total input length, both `W`-indexed DP and `2^(n/2)` search can still take `2^(Theta(sqrt(L)))` time.

I tested gcd normalization against a shared-factor instance and against a gcd-1 instance. It preserves both answers, and the gcd-1 case receives no shrink.

## Proximity route under test

Jin sorts by value/weight ratio and starts from the greedy prefix `G`. An optimal solution is written `(G - B) + A`. Optimality implies the weights changed into and out of `G` have no equal nonempty subset sum. The paper derives `|A| + |B| ≤ 2 w_max`, then uses weight classes, item ranks, and bounded DP tables. It explicitly handles `w_max > n^2` by falling back to capacity DP with time at most `O(w_max^2)`. These are exact improvements, but their proof and fallback still use the numeric weight range. [Jin, Sections 2.1–2.3 and 3](https://arxiv.org/abs/2308.04093).

A concrete transform that is safe is common-factor normalization. Scaling all weights and capacity by the same integer leaves feasible subsets unchanged; the Lean theorem proves the equivalent quotient form when the divisor divides every weight. Rust applies the gcd. This removes a representational factor, but it stops at gcd 1. The current tests include both a shared-factor case and a gcd-1 case.

The open proof obligation is a deterministic exact replacement for the numeric-range lemma: either bound the useful exchange/frontier by a polynomial in `n` and the input bit lengths, or show how to update a compact exact representation without expanding that many states. The no-common-subset-sum condition alone has not supplied that bound here. Any proposed pruning still needs a proof that it keeps a target-reaching subset. Approximation, expected-case analysis, and small-item bounds do not fill that gap.
