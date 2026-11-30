# Assignment branch count on the Petersen graph

**Status: OPEN.** The exact assignment branch-and-bound returns the right NO answer here, but visits many states on a 10-city input. This is one finite run, not an asymptotic lower bound.

## Instance

Use the Petersen graph as the cost-1 edges and give every other off-diagonal edge cost 2. Set the budget to 10. A tour of cost at most 10 must use only Petersen edges. A minimum assignment cycle cover costs 10 and has two cycles, so the polynomial filter alone returns `UNKNOWN`. A direct path enumeration in the external probe confirms there is no cost-1 Hamiltonian tour.

The 15 cost-1 edges are the outer 5-cycle, the inner star 5-cycle, and the five spokes:

```text
(0,1),(1,2),(2,3),(3,4),(4,0)
(5,7),(7,9),(9,6),(6,8),(8,5)
(0,5),(1,6),(2,7),(3,8),(4,9)
```

## Result

The external probe runs the same Hungarian relaxation and recursive cycle-breaking code as `assignment.rs`, with a counter added to `exact_search`. It reports:

```text
Petersen 1/2-TSP: min cover cost=10, cycles=2; brute force confirms no cost-1 tour; exact branch says None, search_nodes=395583
```

Run the probe outside the repository:

```sh
rustc --edition=2024 -D warnings -O /Users/aditauqir/Code/pnp-check/tsp-petersen-branch/petersen_probe.rs -o /tmp/tsp-petersen-probe
/tmp/tsp-petersen-probe
```

This shows the current exact branch rule can explore a large tree even on a small structured NO instance. It does not prove that every branch-and-bound method is exponential, and it gives no lower bound for TSP algorithms in general. The folder stays open.
