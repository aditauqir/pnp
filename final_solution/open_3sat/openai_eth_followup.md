# OpenAI ETH paper follow-up

Status: SAT stays open. This paper gives a deterministic subexponential exact counter for fixed-width SAT, not a polynomial-time SAT solver and not P = NP.

## Result and Lean scope

For each fixed clause width `k`, the Oct. 25, 2026 paper counts satisfying assignments in

`(n + m)^O_k(1) * 2^O_k(n log log n / sqrt(log n))`.

When `m <= Dn` for fixed `D`, it gives `(n + m)^O_{k,D}(1) * 2^O_{k,D}(n / sqrt(log n))`. SAT follows by checking whether the count is positive. These are Theorem `thm:main`, paper source lines 73–85. The count is exact, the paper uses `k` fixed as `n` grows (lines 65–72), and the claimed space is polynomial in `n+m`.

The Lean scope note says its formalized machine has the weaker runtime `(L+1)^O_k(1) * 2^O_k(n (log log n)^2 / sqrt(log n))` and polynomial visited space, with `L` the canonical input bit length (scope note lines 9–11). `SqrtLogSpace/Final.lean` proves `compiled_exact_count_and_sat`, derives `exact_count_and_sat` and `original_sat_main`, and includes `#print axioms` commands (lines 10–69, 74–102, 184–201). The separate `ComparatorChallenges/SubexponentialSAT.lean` is only a comparator statement and its theorem ends in `sorry` (lines 191–218); do not confuse it with `Final.lean`. The formalization catalog points to `Final.lean`; the comparator config permits only `propext`, `Quot.sound`, and `Classical.choice`. A source-graph scan of the 2,619 local Lean modules imported by `Final.lean` found no `sorry` or custom `axiom` declaration. It left 51 imports to Lean/Mathlib external to this repository. I did not run the upstream Lake build, so this is a source/config audit, not an independent compile result.

## What still costs more than polynomial time

The paper's general exponent is still superpolynomial in `n`: `n log log n / sqrt(log n)` divided by `log n` tends to infinity. The sparse bound has the same issue because `n / sqrt(log n) / log n` also tends to infinity. So the stated upper bound is superpolynomial in `n` on polynomial-size instances; it is not a lower bound against a different algorithm.

The bottleneck is visible in the counting routine. Its enumeration cost is the product of Taylor-data choices `C_q = sum_{j<=q} 2^j binom(n,j)`, measurement choices `(2D+1)^(2 tau n)`, and assignments within one group `2^(2n/r)` (paper lines 2033–2063 and 952–1003). With the paper's parameters `r = Theta(sqrt(log n)/(log log n)^2)`, `Q = Theta(log n/log log n)`, and `R = Theta(sqrt(log n))`, each cost contributes an exponent on the order of `n (log log n)^2 / sqrt(log n)`. In particular, the local-group enumeration alone has `n/r = Theta(n (log log n)^2 / sqrt(log n))`, which is `omega(log n)`. Raising `r` to make that term polynomial also changes `D = r^(2Q)` and the Taylor order `q = Theta(nR/Q)`; the displayed balance no longer gives a polynomial count. This is the precise parameter obstacle for this construction, not an impossibility proof.

## A narrow family where direct inclusion-exclusion is polynomial

The paper's Lemma `boolean-differences` uses subset Möbius inversion to recover a sum from Boolean substitutions (paper lines 1933–1962). A direct SAT version gives a polynomial-time exact counter for general CNF with at most `c log_2 n` clauses, for fixed `c`, when all `n` variables appear in the standard input encoding. Since the input length `L` is at least `n`, there are at most `2^m <= (2n)^c <= (2L)^c` clause subsets:

`#SAT(F) = sum_{S subseteq clauses} (-1)^|S| * |intersection of the falsifying-assignment sets for clauses in S|`.

For each subset `S`, mark every variable forced by making its selected literals false. Opposite forces make the intersection empty; otherwise, if `a(S)` distinct variables are fixed, the intersection has `2^(n-a(S))` assignments. Scanning the selected literals and updating the signed count costs polynomially many bit operations per subset, so the total is polynomial in `L` under this clause-count bound. This case can have wide clauses. It is not a useful asymptotic subcase of fixed-width 3-SAT: if every variable appears and each clause has width at most fixed `k`, then `n <= k*m`; combining that with `m <= c log_2 n` leaves only bounded `n`. Thus this identity gives no polynomial solver for unrestricted 3-SAT.

Check performed inside the repository: a Rust program enumerated all 256 subsets of the eight signed 3-literal clauses on three variables, computed the count by this inclusion-exclusion formula, and matched it against brute force for every formula. Command: `rustc -O probes/legacy/eth_ie_check.rs -o probes/legacy/eth_ie_check && probes/legacy/eth_ie_check`. The check is finite sanity evidence; the general identity follows from inclusion-exclusion, not from this run.

## Next experiment

The next useful work is to formalize the `boolean-differences` SAT specialization and its logarithmic-clause bound, then look for a new measurement design that permits much larger `r` without making `D` too large. Keep the 3-SAT folder open until there is a polynomial bound for unrestricted 3-SAT.

## Parameter attack on the paper's current construction

The paper's overview uses `q = Θ(nR/Q)` and has a local-group factor `2^(2n/r)`. Its construction also sets `D = r^(2Q)`, uses `Q = Θ(log n / log log n)`, and establishes `D <= (2n)^(1/128)`. Keeping those construction bounds forces `r <= (log n)^C` for some constant `C`: take logs of `r^(2Q) <= (2n)^(1/128)` and use the lower bound on `Q`. Then `n/r >= n/(log n)^C = ω(log n)`, so `2^(2n/r)` alone is superpolynomial. To make this factor polynomial, one would need `r = Ω(n/log n)`; with the same `Q`, that makes `D = r^(2Q)` superpolynomial and violates the stated design bound. This rules out a simple parameter retuning inside these simultaneous constraints. It does not rule out a different design or another SAT algorithm.

The paper theorem's exponent `n log log n / sqrt(log n)` and the Lean scope note's `n (log log n)^2 / sqrt(log n)` are not identical. Both are `o(n)` and `ω(log n)`, so both give subexponential but superpolynomial time. The extra `log log n` factor is a formalization-scope difference; it changes the detailed bound but not that classification.

## Sources

- [Paper source](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/main_full_version.tex#L65-L85): fixed-`k` exact counting theorem and SAT reduction; [three-cost formula and parameter choice](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/main_full_version.tex#L952-L1003); [Boolean-differences lemma](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/main_full_version.tex#L1933-L1962).
- [Lean scope note](https://github.com/openai/math/blob/main/lean/docs/378.md#L9-L11).
- [Proved Lean file](https://github.com/openai/math/blob/main/lean/OAI/Algorithms/SubexponentialSAT/SqrtLogSpace/Final.lean#L10-L69), [derived theorems](https://github.com/openai/math/blob/main/lean/OAI/Algorithms/SubexponentialSAT/SqrtLogSpace/Final.lean#L74-L102), and [main theorem plus axiom print commands](https://github.com/openai/math/blob/main/lean/OAI/Algorithms/SubexponentialSAT/SqrtLogSpace/Final.lean#L184-L201).
- [Statement-only comparator](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/SubexponentialSAT.lean#L191-L220), [permitted Lean axioms](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/SubexponentialSAT.json), and [formalization catalog entry](https://github.com/openai/math/blob/main/lean/formalization.yaml#L1827-L1829).
