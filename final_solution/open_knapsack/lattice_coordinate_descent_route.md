<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Lattice coordinate descent stress test

## Strategy under test

For the CVP embedding in `lattice_cvp_route.md`, round every target coordinate `1/2` down to zero. Then, for each lattice coefficient, find its exact best integer replacement while holding all other coefficients fixed. Choose the single replacement with the greatest strict decrease in squared distance; stop when no coordinate improves it.

For weight `a` and residual `r` from all other coordinates, the coordinate objective is `(2x−1)² + 16(ax+r)²`. Its real minimum is at `x*=(1−8ar)/(2+8a²)`, so checking `floor(x*)` and `ceil(x*)` finds the exact best integer replacement. This makes each update deterministic and polynomial in the coefficient bit lengths. It does not make the global search exact.

## A family where it gets stuck

For `m ≥ 2`, take weights `[B, 3, 4, 8, …, 2^m]`, with `B=2^(m+1)`, and target `T=B−1`. The small weights sum to `T`, so the instance is YES. There are `n=m+1` items.

Starting at all zero, the best single-coordinate move selects the heavy item once: its residual is `1`, and the distance score is `n+16`. For a small item `a`, coefficient `x=0` leaves residual `T`; `x=1` leaves residual `T−a ≥ 3`. For `x∉{0,1}`, its coordinate term is at least 9. If the residual is nonzero, the last term adds at least 16, for total score at least `n+24`. If the residual is zero, then `x=T/a>1`; since `T` is odd, `x` cannot be 2, so the coordinate term is at least 25 and the score is again at least `n+24`. Thus no single small item beats the heavy move's score `n+16`.

After selecting the heavy item, changing its coefficient alone moves the sum farther from `T`. Changing a small coefficient `x` gives residual `1+a x`, whose absolute value is at least `2` for any nonzero integer `x`. Thus the heavy-only vector is a strict local minimum against every one-coordinate integer move.

The exact vector selects every small item and has score `n`. It is the only binary vector summing to `T`: the heavy item is too large, and `T` is the total of all small items. It differs in all `n` coordinates. The weights' total binary encoding length is `Θ(m²)`, so this is a `Θ(√L)`-coordinate escape in an input of `L` bits. Any rule that searches only a fixed number of coordinate changes can miss the exact vector.

`lattice_coordinate_descent.lean` proves the three-item case `[8,3,4]`: the exact vector has score 3 while the heavy-only vector has score 19 and no one-coordinate integer replacement has lower score. The Rust probe `probes/legacy/knapsack_lattice_coordinate_probe.rs` implemented the exact coordinate update and found the same trap for every `m` from 2 through 24.

## What remains

This refutes this deterministic rounding plus coordinate-descent strategy; it does not refute the lattice embedding or other CVP algorithms. The rank-one Gram matrix still leaves a global subset-sum choice: the diagonal term is identical for every binary vector, so the only way to reach score `n` is to find a binary vector with exact weighted sum `T`.

The next concrete invariant is the minimum number of coordinates that must change from a low-distance local minimum to reach score `n`. This family makes that number `n=Θ(√L)`, so a small-exchange guarantee is false. A useful next attack would need a polynomial-bit method that finds the required large exchange without enumerating its `2^n` candidates. Knapsack remains open.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
