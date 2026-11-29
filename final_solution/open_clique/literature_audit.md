# Audit of a claimed polynomial CLIQUE method

[Dharmarajan and Ramachandran, arXiv:1903.10700](https://arxiv.org/pdf/1903.10700) claim that `ωMAX` solves maximum clique in `O(n⁴)` time. Its pseudocode sorts vertices by nonincreasing degree (PDF p. 5). Proposition 5.9 instead proves that some order works by comparing the clique numbers of `G−a` and `G−b` (PDF pp. 9–10); choosing the larger child requires knowing those unknown clique numbers. The authors explicitly acknowledge that the needed order is not constructed (PDF p. 12). A literal recursive construction would solve both smaller clique instances, but this only shows that the proof gives no polynomial construction; it is not a lower bound against a different method.

The bare existence claim is also easy if the solution is already known: list a maximum clique first, and each prefix of it is added by the algorithm's adjacent-last-vertex branch. This does not supply a way to find that order from the input.

The specific branch choice in Proposition 5.9 is itself hard to compute. Given a graph `H` and target `t`, take the disjoint union of `H` and a `t`-vertex clique. Add nonadjacent vertices `a,b`; connect `a` to every vertex of `H`, and `b` to every vertex of the added clique. Then `ω(G−a)=max(ω(H),t+1)` and `ω(G−b)=max(ω(H)+1,t)`. The second value is strictly larger exactly when `H` has a clique of size at least `t+1`. Thus deciding which child is larger would decide CLIQUE. Lean checks this arithmetic equivalence in [`omegaMAX_counterexample.lean`](omegaMAX_counterexample.lean). This rules out the literal “compute both child values and choose the larger” as a polynomial construction unless P=NP; it does not rule out another way to construct a working order.

A direct transcription of the listed steps fails for one valid degree order. Use vertices `0..7` and edges

`(0,1), (0,2), (0,3), (0,5), (0,6), (0,7), (1,4), (1,5), (1,6), (1,7), (2,3), (2,4), (2,5), (2,6), (3,4), (3,6), (3,7), (4,5)`.

Their degrees are `[6,5,5,5,4,4,4,3]`. Descending degree with ascending vertex ID gives `[0,1,2,3,4,5,6,7]`. The transcription returns clique `[0,2,3]` of size 3, while `[0,2,3,6]` is a clique of size 4. Lean verifies the degree sequence, the run's exact returned list, and the larger witness in [`omegaMAX_counterexample.lean`](omegaMAX_counterexample.lean).

Ties matter. Exhaustive evaluation of the 36 degree-sorted orders for this graph gives 34 outputs of size 4 and 2 outputs of size 3. This refutes the ascending-ID tie rule and shows that not every order allowed by the pseudocode works. It does not rule out a different order-selection method or establish that no polynomial-time CLIQUE algorithm exists.
