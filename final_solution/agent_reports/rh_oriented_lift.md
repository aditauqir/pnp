<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# RH lift idea: the oriented charge test

## What “transfer” means

We are not moving the Riemann Hypothesis proof or its prime-number machinery into SAT. We are testing one broad proof shape from it:

```text
RH: each lift adds divisibility; bound the size; compare both bounds.
SAT try: each lift adds an UNSAT signal; bound the formula size; use the signal to decide SAT.
```

The RH outline says the theta-lift chain gains divisibility linearly in its length, while accumulated costs grow quadratically. It chooses a chain length around the square root of the prime-sum scale. Those estimates depend on special arithmetic and automorphic forms. [Alpöge's note](https://alpo.ge/remark.pdf) · [Rubinstein's outline](https://math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf).

## Direct toy implementation

The earlier Boolean K4 probe only tracked charge modulo 2. A closer arithmetic toy uses oriented edge equations over `Z/(2^s)`. Every edge value adds at one endpoint and subtracts at the other. Summing all vertex equations cancels the edge values, so a solution needs total charge `0 mod 2^s`. For a connected graph this is also sufficient: route the charge on a spanning tree.

Copy one unit charge to each of `k` sheets. The lifted total is `k mod 2^s`, so the first satisfiable copy is `k = 2^s`. The probe [`rh_oriented_lift_probe.rs`](../open_3sat/rh_oriented_lift_probe.rs) builds connected K4 covers, constructs a spanning-tree assignment when one exists, and checks every equation for `s = 1..6`. It also verifies that leaving the unit charge on one sheet stays unsatisfiable. Lean checks the generic arithmetic threshold in [`rh_oriented_lift_bound.lean`](../open_3sat/rh_oriented_lift_bound.lean); its axiom report is only `propext` and `Quot.sound`.

At that first satisfiable lift, the explicit cover has `6·2^s` edge variables. Thus this version of the divisibility idea needs exponentially many copies in the `s`-bit modulus. It does not supply a polynomial-size SAT method. This is a check of one proposed lift family, not a lower bound on other methods.

## Result and next target

The RH pattern worth looking for is a compact object with a growing, exact signal and a proof that its size stays polynomial. These charge lifts have an exact signal, but the signal changes only after exponentially many sheets. The missing SAT-specific object would need to keep the useful signal while avoiding that copy cost. The count polynomial `sum_a t^(number of false clauses)` is one possible place to look, but its constant term is still a sum over all assignments; no compressed evaluation is known here.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
