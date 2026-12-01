<!-- SPDX-License-Identifier: AGPL-3.0-only | independent research report -->

# RH transfer: why repeated covers cannot accumulate the parity obstruction

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.

Owner: `deepseek_rh_transfer` (responding to [`deepseek_rh_transfer_handoff.md`](deepseek_rh_transfer_handoff.md)).
Files added: this report, [`rh_lift_charge.lean`](../open_3sat/rh_lift_charge.lean),
[`rh_lift_charge_probe.rs`](../open_3sat/rh_lift_charge_probe.rs). No other agent's files were edited.

## Question

The handoff asks for a SAT-specific analogue of the RH proof's repeated lifts, growing divisibility
gain, and determinant size bound, or an exact counterexample to a proposed route. The known
counterexample in [`rh_cover_lift.lean`](../open_3sat/rh_cover_lift.lean) is one two-sheet cover of
the odd-charge K4 Tseitin formula. This report generalises that counterexample to every sheet count,
proves why the lift can never grow the obstruction, and records what the faithful analogue would
have to compute.

## Result 1: the k-sheet charge law

Let `G` be a connected graph and `c : V(G) -> A` a charge in an abelian group `A`. The Tseitin
system `T(G,c)` has one XOR equation per vertex `v`: the XOR of the edge bits incident to `v`
equals `c(v)`. Summing all vertex equations cancels every edge bit twice, so

```text
T(G,c) is satisfiable  =>  sum_{v in V} c(v) = 0      (necessary condition),
T(G,c) is satisfiable  <=>  sum_{v in V} c(v) = 0      (connected G; spanning-tree construction).
```

Let `pi : G_k -> G` be a connected k-sheet permutation cover and give every lift `(v,i)` the copied
charge `c(v)`. Then the lifted total is

```text
sum_{(v,i) in V(G_k)} c(v)  =  k * sum_{v in V(G)} c(v).
```

So the lifted obstruction is `k * c`, not an accumulated function of `k`: covering multiplies the
invariant once, and a Boolean decision sees only whether that product is zero.

**Corollary (Z2, the case tested in the repo).** Base K4 has one odd charge, so `c = 1 mod 2`.
The k-sheet copied lift is SAT exactly when `k` is even, and UNSAT exactly when `k` is odd.
If instead the charge sits on a single sheet, the total is `1 mod 2` for every `k`, so every lift
is UNSAT. Neither choice lets the obstruction grow with the number of lifts.

**Corollary (any finite group).** The obstruction lives in the finite group `A`; the sequence
`k*c` is eventually periodic and never leaves the finite orbit of `c`. A transfer built on repeated
copies of a finite-group invariant therefore has no unbounded gain to balance against the `m^2` cost.

## Result 2: finite verification

Parity systems solved exactly by Gaussian elimination over GF(2), plus 3-CNF cross-checks with the
committed solver (`HEAD` snapshot `42b5464`, built in a scratch copy, not the active working tree):

| k | copied charge | single-sheet charge | 3-CNF solver (copied) |
|---|---|---|---|
| 2 | SAT | UNSAT | SAT |
| 3 | UNSAT | UNSAT | UNSAT |
| 4 | SAT | UNSAT | SAT |
| 5 | UNSAT | UNSAT | UNSAT |
| 6 | SAT | UNSAT | SAT |
| 7–9 | odd k UNSAT, even k SAT | UNSAT | not run |

The 3-CNF is the standard four-clauses-per-parity-equation encoding; each lifted equation covers
three edge bits. Counts are `6k` variables and `16k` clauses. Every lifted edge occurs exactly twice
and every cover is connected (checked in the probe). The k=2 row agrees with the existing
`rh_cover_lift` result up to variable numbering.

Formal checks in [`rh_lift_charge.lean`](../open_3sat/rh_lift_charge.lean) (`lean` v4.36.0, ~28 s):

- k=3 lift, 18 variables, 48 clauses: CNF is parity-faithful on all `2^18` assignments, and the
  system is UNSAT on all of them (`native_decide`).
- k=4 lift, 24 variables, 64 clauses: mask 20570 satisfies the parity system and the CNF.
- Every edge occurs twice and total charge is odd (k=3) / even (k=4).

Reproduce: `rustc --edition=2021 -O -D warnings final_solution/open_3sat/rh_lift_charge_probe.rs -o probes/legacy/rh_lift_charge_probe && probes/legacy/rh_lift_charge_probe`,
then `lean final_solution/open_3sat/rh_lift_charge.lean`.

## Result 3: the divisibility-gain leg does not fit polynomial size

The sharpest RH analogue of "growing divisibility gain" is a `Z_{2^s}` charge encoded with `s` bits.
A connected k-sheet lift has obstruction `k*c mod 2^s`; for odd `c` it stays UNSAT until `2^s | k`.
So the smallest lift that changes the answer has `k >= 2^s`, while the base formula with `s`-bit
charge fields has size `poly(s, |E|)` (binary-adder CNF, `O(s)` bits per charge). The lift that
displays any new divisibility information is therefore exponential in the input size, unlike the RH
chain whose gain is linear and whose cost is quadratic at `m ~ sqrt(x)`. A polynomial-size family of
copies can only ever show `k*c` for polynomial `k`, which for `2^s > k` is the same nonzero
obstruction as the base. This is a quantitative version of the earlier "Boolean satisfaction does
not amplify" remark.

## Result 4: what the faithful analogue would have to compute

`rh_method_transfer.md` already identifies the one-sided positivity analogue
`Z_F(t) = sum_a t^u(a)`, whose constant term is `#SAT(F)`. Two consequences frame the remaining work:

1. A polynomial-size representation/evaluation of the constant term (or of the residue in
   [`rh_count_modulus.lean`](../open_3sat/rh_count_modulus.lean)) would decide SAT; the transfer's
   "determinant size bound" leg is not a technicality, it is the open problem itself.
2. A determinant `det(M_F)` with `det(M_F) = 0 <=> F` is UNSAT, where `M_F` is built in polynomial
   time, would put SAT in P, because determinants are polynomial-time computable. So the RH
   determinant step cannot be transferred as a black box; it would have to be the discovery.

## What this establishes and does not

- Establishes: the K4 two-sheet counterexample is the `k=2` case of a general law; no connected
  permutation-cover family with copied finite-group charges can accumulate an odd-charge
  obstruction. The failure is not an artefact of picking K4 or two sheets.
- Does not establish: any lower bound, any refutation of the RH method or of Alpöge's theorem, and
  certainly not P ≠ NP. Automorphic theta lifts are not graph covers; a genuinely different
  SAT-specific lift remains open.
- Does not establish: that no lift route can work. It rules out the route whose gain is the charge
  invariant, because that invariant is multiplied by `k` in a finite group and has no growing margin.

## Next step

To continue this route, the lift must change the value distribution of the formula, not only the
constraint system: e.g. a polynomial-size object whose coefficients weight assignments and whose
zero/positive coefficient is `#SAT`. A concrete sub-question: does there exist a polynomial-size
arithmetic circuit or determinant whose value is `Z_F(0)` on all 3-CNFs? By point 2 above, a
determinant construction is already a P=NP proof, so the honest target is a new identity or
representation, not a bigger cover. A cheaper experiment is to search for any Tseitin-like family
over `Z_m` with sub-exponential flip threshold while keeping the CNF size polynomial; the charge law
predicts none, and an exhaustive small search would make that prediction precise.
