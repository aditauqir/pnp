# Motzkin local maxima family

The Motzkin–Straus objective has exponentially many nonglobal local maxima on this family, so local optimization has no worst-case guarantee by itself.

For integer `r≥2`, let `H_r` be complete `r`-partite with three vertices per part. Add a disjoint `K_(r+1)`, giving `G_r=H_r ⊔ K_(r+1)`. The graph `H_r` has `3^r` different maximum cliques: choose one of three vertices from each part. Its clique size is `r`, while `G_r` has clique size `r+1`.

For each selected `r`-clique in `H_r`, give its vertices weight `1/r` and all other vertices weight zero. The objective value is `(r−1)/(2r)`. This point is locally maximizing: within `H_r`, writing `p_i` for total weight on part `i`, the objective is `½(1−Σ p_i²)` and is maximized at equal part weights. If a small mass `ε` is moved to the separate `K_(r+1)`, the best possible value is at most

`(1−ε)² (r−1)/(2r) + ε² r/(2(r+1))`,

which is strictly below the local value for all sufficiently small `ε>0`. The global maximum is instead `r/(2(r+1))`, attained by the larger clique. Thus there are `3^r` suboptimal local maxima. A Rust check enumerated `r=3`: it found 27 such clique supports and global clique size 4.

This does not rule out a deterministic global optimizer with a different method. It rules out using an arbitrary local optimum as the exact answer; multiple starts have no polynomial worst-case guarantee from this argument. The global optimizer still has to prove an upper bound over the whole simplex, the unresolved step in the Motzkin–Straus route described in [`rank_one_search.md`](rank_one_search.md).

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
