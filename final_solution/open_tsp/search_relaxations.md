# Dijkstra and A* search for TSP

## State and exact search

The state is `(visited_mask, last_city)`, starting at `(1, 0)`. An edge adds one unvisited city. A full state adds its last edge back to city 0 and reaches a separate goal. Dijkstra uses `h = 0`. There are at most `n * 2^n` distinct state keys. This is the same subset-state shape used by Held–Karp, with a different search order. An inconsistent heuristic can reopen a key, so this is not a bound on total queue pops.

## A* lower bound

For a state, let `R` be the unvisited cities. The source rows are `{last} ∪ R`; the allowed target columns are `R ∪ {0}`. For each source, take its cheapest non-self edge to an allowed target, then sum these row minima. A completed route uses one such edge from each source, so this sum cannot exceed the completion cost. The Lean file proves this pointwise-sum fact for any number of rows and legal target choices.

This is the row-only assignment relaxation. It drops the full assignment rule that each target column must be used once, so multiple rows may choose the same target. That makes the bound cheap and weaker. `--astar-assignment` runs Hungarian on the same source and target sets. It enforces unique targets, but can still form disconnected cycles; any valid completion is one of its assignments, so its optimum is also a lower bound.

`--astar-mst` uses `MST(R) + min(last,R) + min(R,0)`. The internal part of any completion over `R` is a spanning path, and the two endpoint terms are no larger than the chosen endpoint edges. `--astar-max` takes the larger of this and the full assignment bound. The Lean file checks the arithmetic lower-bound core; it does not formalize Prim or the Hungarian implementation. All A* modes reopen a state if a cheaper `g` is found.

## Checks

`search_relaxations.lean` checks the row-bound proof, that each state has `r+1` source rows and target choices, safe pruning by an admissible bound, the abstract full-assignment minimum fact, the MST endpoint arithmetic, the `(mask,last)` slot count `n * 2^n`, and the unit-cost eight-city count `449`. External Rust runs compared row-min A* and Dijkstra with brute force on all 1,096 symmetric 1/2-cost complete graphs for `n = 3, 4, 5`, at the optimum bound and one below it. They also matched Held–Karp's optimum on all 1,096. Full-assignment A*, MST A*, and `max(assignment,MST)` matched brute force on the same graphs at both bounds.

On a complete eight-city graph with every edge cost 1 and bound 8, Dijkstra expanded 449 states. All four A* bounds expanded 8. For unit costs, Dijkstra expands every reachable nonterminal state before the cost-8 goal: `1 + (n-1)·2^(n-2)`, which is 449 at `n=8`.

A harder family has a cheap clique of `n-2` cities and a cheap pair; every cross edge costs 2. A tour must cross between these two groups twice, so its minimum is `n+2`; set `B=n+1`. At `n=14`, Dijkstra expanded 53,249 states. Row-min and full-assignment A* each expanded 11,265. MST and `max(assignment,MST)` each expanded 11,254. Across `n=8,10,12,14`, row-min/full assignment expanded 81, 449, 2,305, 11,265; MST expanded 76, 442, 2,296, 11,254. On the eight-city cheap-star graph with `B=13`, the optimum is 14; Dijkstra expanded 449, row-min A* 442, and full assignment and MST proved NO at the root with 0 expansions.

For the clique-plus-pair family, row-min and full-assignment A* keep the root and every state `(visited={0}∪T, last∈T)` for nonempty `T` in the clique. This gives `1 + (n-3)·2^(n-4)` states. MST also keeps the states with at least one clique city left, but prunes the final clique layer: `1 + (n-3)·(2^(n-4)-1)` states. These counts match the measured sizes above.

## Result and next step

The bounds help on some inputs, but the clique-plus-pair family still makes A* visit exponentially many states. MST only saves a small number of states in the sizes measured. No polynomial worst-case bound follows, and the folder stays open.

## Prior work

- [Hart, Nilsson, and Raphael (1968)](https://doi.org/10.1109/TSSC.1968.300136) give the A* optimality framework for admissible heuristics.
- [Switching from Bidirectional to Unidirectional Search (IJCAI 1999)](https://ijcai.org/proceedings/1999/167) uses an MST of unvisited cities as a TSP heuristic.
- [Little, Murty, Sweeney, and Karel (1963)](https://doi.org/10.1287/opre.11.6.972) use assignment-based lower bounds in exact TSP branch-and-bound.
- [UT Austin OR notes](https://utw11041.utweb.utexas.edu/ORMM/supplements/methods/dpmethod/S2_reaching.pdf) describe the row-minimum relaxation and distinguish it from full assignment by dropping column uniqueness.

## Run

Build with `rustc --edition=2024 -O search.rs -o tsp-search`. Give it the same input as `solution.rs`: `n B`, then an `n × n` symmetric cost matrix. Modes are `--dijkstra`, `--astar`, `--astar-assignment`, `--astar-mst`, and `--astar-max`.
