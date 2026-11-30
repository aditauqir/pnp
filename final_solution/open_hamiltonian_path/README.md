# P = NP [open]

This folder has an exact Hamiltonian Path search. It uses a table for every vertex subset and records which vertices can end a path through that subset. It returns a path when one exists.

The method is exponential: O(n²·2ⁿ) time and O(2ⁿ) machine words. It does not prove a polynomial algorithm, so this problem stays open.

![Hamiltonian Path subset search](https://kroki.io/mermaid/svg/eNo1yr0KwjAUhuE9V_EtJVNvoINifwYXLegiIUNaj6YQ05KcKNL23kXB9X3eLJsHP3CBWbKlB8kC0lPiYJxc1ywTNze-emsC41wL7NTeT4lxD2ayGnm-QanKNLgrYuoiMeoWbDpHWqD8eTW3hi1SpAjjHJ4UeOgpbleB6nssb4oLanVpTvqf_LigUYej_gBXEzMU)

Input is `n m`, then `m` undirected edges on vertices `0` through `n-1`. Run `rustc solution.rs -o hamiltonian-path` and pass the input file name.

`proof.lean` checks the certificate conditions and a local endpoint step. `audit.md` covers those checks and algebraic search attempts.

## Other checked routes

- [Color coding and trace inclusion-exclusion](color_coding_route.md)
- [Fixed DAG orientation](dag_orientation_route.md)
- [Degree-cost spanning-tree reformulation](degree_cost_spanning_tree_route.md)
- [Kronecker coefficient extraction attempt](kronecker_coefficient_route.md)
- [A* with an MST relaxation](astar_mst_relaxation.md)
- [Twin-class count DP state growth](twin_class_dp_route.md)
