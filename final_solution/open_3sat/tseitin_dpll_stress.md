# Unit-propagation DPLL stress probe

Status: empirical heuristic check only. It does not give an asymptotic lower bound for DPLL or a result about P vs NP.

The standalone Rust generator/probe is at `/Users/aditauqir/Code/pnp_tseitin_probe/tseitin_probe.rs`. It has an AGPL-3.0-only SPDX header. Reproduce with:

```sh
rustc -O /Users/aditauqir/Code/pnp_tseitin_probe/tseitin_probe.rs -o /tmp/tseitin_probe
/tmp/tseitin_probe
```

## Formula construction

For requested variable count `n`, use `E = 3 floor(n/3)` active variables, one per edge, and `V = 2E/3` vertices. The other variables are isolated. Generate a connected simple 3-regular graph by giving each vertex three stubs, shuffling all stubs with XorShift64, pairing consecutive stubs, and rejecting loops, repeated edges, or disconnected graphs. Try attempts `0..10,000` in order; attempt `a` uses seed `base + a·0x9e3779b97f4a7c15` with wrapping `u64` arithmetic. The Fisher-Yates shuffle walks indices downward and chooses `next() mod (i+1)`.

At vertex 0 set parity charge 1; set every other charge to 0. For each degree-3 vertex, encode `edge_a XOR edge_b XOR edge_c = charge` by adding one 3-clause for each of the four assignments with the wrong parity. XORing all vertex equations cancels every edge twice but leaves total charge 1, so each generated CNF is unsatisfiable. Every input clause has length 3, so there are no initial unit clauses.

For each `n`, the probe checks graph-seed indices `1..=12`, with `base = index·0x9e3779b97f4a7c15` (wrapping). It records the minimum, upper median, and maximum DPLL node count using max-occurrence branching with the lowest variable ID as the tie-break, then reruns the hardest of those 12 graphs with four tie-breaks. The node cap is 5,000,000; no run reached it.

## DPLL being measured

At each node, repeatedly scan clauses and assign any unit literal until there is no unit or a conflict. If unresolved clauses remain, count each unassigned literal occurrence, choose a variable with maximum total occurrence, branch false first and true second, and return SAT if either branch is SAT. The probe does not use learning, restarts, pure-literal elimination, or component splitting. Tie-breaks are lowest ID, highest ID, seeded random among tied candidates (seed 7781), and greatest `|positive occurrences - negative occurrences|` (remaining ties select the last candidate). The reported value is recursive calls, including the root.

## Results

The edge-variable column excludes isolated padding variables.

| Total variables | Active edge variables | Clauses | Lowest-ID sample nodes: min / upper median / max | Hardest seed index | Lowest ID | Highest ID | Seeded random | Sign balance |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 16 | 15 | 40 | 127 / 191 / 191 | 5 | 191 | 191 | 143 | 191 |
| 24 | 24 | 64 | 1,023 / 1,023 / 1,535 | 12 | 1,535 | 1,023 | 1,519 | 1,023 |
| 32 | 30 | 80 | 4,095 / 4,095 / 4,095 | 1 | 4,095 | 4,095 | 5,547 | 4,095 |
| 40 | 39 | 104 | 32,767 / 32,767 / 65,535 | 1 | 65,535 | 32,767 | 43,607 | 32,767 |

The exact winning graph seeds are `1663341875487337577` for n=16, `7681369315911520508` for n=24, and `11400714819323198485` for n=32 and n=40. All selected instances were reported UNSAT, as expected from the parity argument. The same n=40 formula took between 32,767 and 65,535 nodes across the four tie-breaks. This shows that unit propagation plus these branching rules can still require many nodes on these small inputs. The samples are not a proof that node count grows exponentially, and the chosen graphs are not certified expanders.
