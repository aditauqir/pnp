<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Signed symmetries for count factors

**Status: OPEN.** The Rust prepass now detects and uses class-local global complementation. The even-flip and arbitrary-flip rows below remain proposals. This is not a general 3-SAT algorithm and has not been compared with the literature.

## Extra symmetries

The existing prepass uses direct swaps inside a variable class. A class of size `k` then has `k + 1` assignment orbits, represented by the number `c` of true variables.

Some formulas also stay the same when selected variables are complemented. Suppose all permutations of a class are already verified symmetries. Let `H` be the verified set of sign flips inside that class. The resulting assignment orbits have these representatives:

| Verified flips `H` | Orbit representative | Number of states | Code |
|---|---|---:|---|
| None | `c = 0, …, k` | `k + 1` | Existing |
| Flip every variable together | `min(c, k-c)` | `floor(k/2) + 1` | Implemented |
| Flip any even number of variables | parity of `c` | at most 2 | Proposed |
| Any subset of variables | one state | 1 | Proposed |

The reason is direct. A global flip sends weight `c` to `k-c`. Even flips can change any bit pattern to another with the same parity. If the group already contains every even flip and also contains an odd flip, every bit pattern is reachable.

The implementation tests whether complementing every variable in a class maps every normalized clause back into the formula. This is an independent symmetry for each class. A future even-flip extension could test a signed swap `x_i → ¬x_j`, `x_j → ¬x_i`; composing it with the already verified plain swap flips both variables, and conjugating by the class's plain swaps gives every even flip. For odd `k`, even flips plus a global complement generate every flip; for even `k`, global complement is already an even flip.

## Exact factors still fit 3-CNF

For each clause, collect every clause obtainable by the verified permutations and sign flips. Clauses in one orbit have the same truth value on any two assignments related by those symmetries. Requiring all clauses in that orbit to hold therefore gives an exact factor on the states of the classes touched by the clause. A 3-clause touches at most three classes.

The implemented complement merge canonicalizes each clause shape against its class-flipped shape; it does not walk the full symmetry group. A broader 3-clause orbit can still be enumerated by choosing at most three class members and at most eight sign patterns, which is polynomial in formula size. The count-factor elimination stays polynomial whenever its intermediate tables stay under the existing polynomial cap. Smaller class domains could let more formulas fit that cap.

## Small checked examples

For three variables, take all four 3-clauses whose negative-literal sets have even size. Their conjunction is true exactly on odd-parity assignments. It is unchanged by variable permutations and by flipping any pair of variables, so its assignment orbits reduce from eight bit strings to two parity states.

The formula `(x₁ ∨ x₂ ∨ x₃) ∧ (¬x₁ ∨ ¬x₂ ∨ ¬x₃)` is true exactly when the true count is one or two. It is unchanged by permutations and by complementing all three variables, so counts one and two are a single orbit.

An external Rust probe enumerated the generated groups and compared their orbits with the representatives above for every class size from one through seven. A second external probe checked the implemented global-complement path against exhaustive SAT on 1,000 random formulas through seven variables and on 30-class SAT/UNSAT instances. Lean proves the global-complement representative rule for any rowwise-invariant predicate; it does not prove the Rust detector or factor builder. These checks do not prove a general solver bound.

## Limit

This only works when the required transformations are actual formula symmetries and act independently within classes. A formula may have no useful signed symmetries. Even with them, the quotient factor graph can have large width and exceed the table cap. The implemented global-complement extension therefore does not give a polynomial algorithm for every 3-CNF.
