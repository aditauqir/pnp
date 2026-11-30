<!-- Copyright (C) 2026 Adi (Noor Tauqir). Licensed under GNU AGPL v3.0. -->

# P = NP [open]

does a complete graph with edge costs have a tour that visits each city once and costs at most B? The code uses a symmetric matrix of nonnegative costs. It reads the costs as binary integers.

## search

`solution.rs` uses Held-Karp subset dynamic programming. It is exact, but it checks exponentially many subsets: O(n²·2ⁿ) time and O(n·2ⁿ) memory. Edge costs are `u64`, B is `u128`, and large tables hit a 512 MiB limit.

`assignment.rs` has a polynomial filter and an exact `--exact` mode. The exact mode branches on separate loops in the minimum cycle cover. It can answer every input, but its worst-case bound is O(n³·2^(n(n-1))) time, still exponential.

![TSP search flow](https://kroki.io/mermaid/svg/eNo1jcsKwjAURPf5ivsD3bgUH5ikKggqKIiECGl7bQolCUlKFeu_W2vdzGLOcOZe2zbXykc4c7ISF6xKHbGA0iunQZkCMtv0SSUkyQKo2GJdJDvlHYQmCxiBHyWhA2SCaVQOQ4S8tqG3RNt4SdhA-YvZnszmQJdvwr9d98TQQSqu6QnaKupx_2PGdrAW-8PfvhGTmxlPwxTw4axBEytVyw-doz9S)

## check

`proof.lean` checks the tour certificate conditions and cost limit. `assignment_attack.lean` checks a 4-city case where the cheapest cycle cover has two zero-cost loops, but a full tour needs a cost-1 edge. See `audit.md` for the exact result and limits.

To run the Held-Karp program, use `rustc --edition=2024 -O solution.rs -o tsp`. Give it `n B`, then an `n × n` symmetric cost matrix, one row at a time. Run `rustc --edition=2024 -O assignment.rs -o assignment`; use `./assignment --exact` for branch-and-bound.

No polynomial exact TSP method is proved here. This folder stays open.

The [Petersen branch probe](assignment_branch_petersen.md) records a 10-city NO instance that takes 395,583 nodes in the current exact branch.

The [log-determinant route](logdet_full_support_route.md) isolates Hamiltonian cycles by a full-support coefficient; extracting that coefficient remains the open step.

The [Kronecker collision note](logdet_kronecker_collision.md) shows why binary weights confuse longer walks with the target monomial unless the series is truncated first.

The [prefix-state bound](prefix_language_state_bound.md) shows why endpoint, visited count, and cost do not make an exact polynomial-size path DP.

The [matrix-multiplication paper audit](matrix_multiplication_route.md) finds no way to remove TSP's exponential subset states. The [Hamiltonian-cycle circuit-bound audit](algebraic_lower_bound_vs_pnp.md) explains why that arithmetic result does not prove `P ≠ NP`.

author: Adi (Noor Tauqir)<br>
license: GNU AGPL v3.0
