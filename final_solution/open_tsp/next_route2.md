# TSP route: separators, then determinant sums

## Target

For every binary-encoded symmetric TSP instance `(C,B)`, decide exactly whether a tour costs at most `B` in time polynomial in the input bit length. This would put Hamiltonian Cycle in P: for any graph `G`, set edge costs to 1, nonedge costs to 2, and `B=n`. A polynomial solver for all such inputs would imply `P=NP`.

## Route 1: separator / treewidth DP

Take a tree decomposition of the cost-1 graph in the 1/2-cost reduction. For a bag, store each boundary vertex's partial degree (0, 1, or 2), plus how the degree-1 vertices are paired by partial paths. Transitions add or forget vertices and edges, reject degree above 2 and closed subtours, and join compatible states. At the empty root, accept only one spanning cycle. This is exact by induction on the decomposition if all these states and transitions are retained.

`separator_pairing.lean` checks the key distinction on four boundary vertices: both pairings give degree 1 at every vertex, but gluing `[(0,1),(2,3)]` to `[(0,2),(1,3)]` connects the boundary, while gluing the second pairing to itself leaves two components. A degree-only signature therefore merges states with different completion behavior. The exact DP must retain connectivity information such as the pairing.

With bag size `t+1`, a direct state bound is at most `3^(t+1)·Bell(t+1) = 2^(O(t log t))`; rank-based methods improve the dependence to single-exponential in `t`, but still exponential. Their polynomial factor also depends on the binary cost bit length, since each stored sum uses `O(L+log n)` bits for edge costs of at most `L` bits. The reduction's cost-1 graph can have treewidth `t=n-1`, so these bounds do not give a polynomial worst-case solver. This route is useful for low-treewidth graphs; it leaves arbitrary graphs unresolved. See [Bodlaender et al. on bounded-treewidth Hamiltonicity algorithms](https://arxiv.org/abs/1803.00927).

## Route 2: determinant / algebraic cycle detection

A plain adjacency-matrix determinant is not a Hamilton-cycle test: its permutation terms are cycle covers, which may contain several disjoint cycles. `determinant_cycle_cover.lean` checks a four-city graph with only arcs `0↔1` and `2↔3`. Its unique allowed permutation is `(0 1)(2 3)`, an even permutation, so the determinant expansion is `+1`; no tour visits all four cities. The Lean file enumerates all 24 permutations and all six rooted tours for this witness.

One possible repair is to cancel disconnected covers or encode the one-cycle condition algebraically. In squarefree-variable encodings, a state records which vertices have appeared; the algebra has `2^n` subset monomials. The check in `determinant_cycle_cover.lean` confirms the recurrence for that basis has 16 terms at four variables. This is the size of this representation, not a lower bound on every possible algorithm. More advanced determinant-sum methods do improve the exponential base: Björklund gives a randomized `O*(1.657^n)` Hamiltonicity algorithm. That is substantial progress over Held–Karp but is still exponential and randomized, not a uniform polynomial worst-case solver. See [Björklund, Determinant Sums for Undirected Hamiltonicity](https://arxiv.org/abs/1008.0541).

For weighted binary TSP, the 1/2-cost subcase already asks whether an arbitrary graph has a Hamiltonian cycle. Thus an exact polynomial method for all costs must at least remove the exponential worst-case for that unweighted subcase. The determinant witness shows why a single ordinary determinant does not do it; subset cancellation methods have an exponential bound. No polynomial invariant or cancellation rule for all inputs emerged from these attempts.

## Result

Neither route gives the required exact polynomial bound. The separator route pays exponentially for boundary connectivity when width is unrestricted. The determinant route either accepts disconnected cycle covers or uses cancellation procedures with exponential worst-case work. These are obstructions to these candidates, not a proof that every approach fails. `open_tsp` stays open. Next, try a structure-derived certificate that forces the cost-1 graph to have one Hamilton cycle and admits a polynomial-time checker, then test it against disconnected cycle covers and the 1/2-cost subtour-LP gap already recorded in `audit.md`.
