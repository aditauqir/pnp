<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Signed symmetries for count factors

**Status: OPEN.** The Rust prepass now detects and uses class-local global, even, and full complementation groups. A focused prior-art check is in `signed_symmetry_literature.md`; no novelty claim is made.

## Extra symmetries

The existing prepass uses direct swaps inside a variable class. A class of size `k` then has `k + 1` assignment orbits, represented by the number `c` of true variables.

Some formulas also stay the same when selected variables are complemented. Suppose all permutations of a class are already verified symmetries. Let `H` be the verified set of sign flips inside that class. The resulting assignment orbits have these representatives:

| Verified flips `H` | Orbit representative | Number of states | Code |
|---|---|---:|---|
| None | `c = 0, …, k` | `k + 1` | Existing |
| Flip every variable together | `min(c, k-c)` | `floor(k/2) + 1` | Implemented |
| Flip any even number of variables | parity of `c` | 2 when `k ≥ 2` | Implemented |
| Any subset of variables | one state | 1 | Implemented |

The reason is direct. A global flip sends weight `c` to `k-c`. Even flips can change any bit pattern to another with the same parity. If the group already contains every even flip and also contains an odd flip, every bit pattern is reachable.

For each class, the implementation checks three transformations against the normalized clause set: flipping all variables, flipping one representative variable, and flipping a pair. Existing swaps let one representative stand for all variables or pairs. A pair flip plus all plain swaps generates every even flip. A single flip generates all flips. An even-flip group plus a global flip is full when `k` is odd; for even `k`, the global flip is already even. Classes of size one cannot have a pair flip and are full only when their single flip preserves the formula.

## Exact factors still fit 3-CNF

For each clause, collect every clause obtainable by the verified permutations and sign flips. Clauses in one orbit have the same truth value on any two assignments related by those symmetries. Requiring all clauses in that orbit to hold therefore gives an exact factor on the states of the classes touched by the clause. A 3-clause touches at most three classes.

Clause shapes are merged under the detected group without walking that group. Under a global flip, compare a class's signs with their simultaneous complement. Under full flips, signs in that class do not distinguish clause orbits. Under even flips, if a clause uses fewer than all class variables, an omitted variable can complete any sign change to even parity, so its signs do not distinguish the orbit. If the clause uses every member, the parity of its negative signs is preserved and recorded in the key. This last case matters for a 3-clause on a class of size three. Each factor still touches at most three classes. Elimination remains polynomial when intermediate tables stay under the existing cap.

## Small checked examples

For three variables, take all four 3-clauses whose negative-literal sets have even size. Their conjunction is true exactly on odd-parity assignments. It is unchanged by variable permutations and by flipping any pair of variables, so its assignment orbits reduce from eight bit strings to two parity states.

The formula `(x₁ ∨ x₂ ∨ x₃) ∧ (¬x₁ ∨ ¬x₂ ∨ ¬x₃)` is true exactly when the true count is one or two. It is unchanged by permutations and by complementing all three variables, so counts one and two are a single orbit.

An external Rust probe enumerated the generated groups and compared their orbits with the representatives above for every class size from one through seven. Another external probe matched exhaustive SAT and model checks on 1,000 random formulas through seven variables, checked a five-variable parity formula to distinguish even flips from global complement, then forced count elimination on 30 parity classes and 40 four-variable even-flip classes. The latter includes clauses that omit a class member and clauses that mention every member. `symmetry_quotient_dp.lean` proves the count representative for any rowwise-invariant predicate; `signed_flip_orbits.lean` proves the even-flip parity classes and full-flip orbit; neither verifies the Rust detector or factor builder. These checks do not prove a general solver bound.

## Limit

This only works when the required transformations are actual formula symmetries and act independently within classes. A formula may have no useful signed symmetries. Even with them, the quotient factor graph can have large width and exceed the table cap. The implementation therefore does not give a polynomial algorithm for every 3-CNF.
