# All-vertex-cut condition attempt

If a Hamilton path loses a set `S` of vertices, at most `|S|+1` path pieces remain. Therefore a necessary condition is `components(G-S) <= |S|+1` for every `S`.

This stronger filter rejects `K2,4`: deleting its two-vertex side leaves four isolated vertices, but the bound is three. It also rejects disconnected triangles. The connected triangle-star no-path graph passes all 4096 subsets, while P6 passes too. Rust checks each subset exactly; Lean checks the K2,4 obstruction.

The direct check takes O(2^n(n+m)) graph-search work. It is exponential, and the connected counterexample shows that even all these necessary cut bounds do not decide Hamiltonian Path.

Status: open; the stronger test still does not decide every graph.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
