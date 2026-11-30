# Fixed DAG orientation attempt

Hamiltonian Path on a directed acyclic graph is easy: test whether a topological order has an edge between every consecutive pair. I tried orienting each undirected edge from the smaller label to the larger label, then using that check.

The external Rust probe at `/Users/aditauqir/Code/pnp-check/hpath-probes/dag_orientation_probe.rs` and the Lean proof reject this shortcut on a yes graph. Its only path is `0-2-1-3`; the fixed orientation points edge `2-1` the wrong way, so the oriented graph has no directed Hamilton path. Choosing an orientation that preserves an unknown path is the hard search. Trying all vertex orders is factorial, and I found no polynomial replacement.
