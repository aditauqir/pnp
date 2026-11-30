<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Work bound for the count prepass

**Status: OPEN.** The count prepass has a polynomial work bound, but it can return `UNSUPPORTED`. This does not bound the DPLL fallback.

Let `C` and `T₀` be the input clause and literal counts, `N` the number of active variables, and `M = C + T₀ + N + 1`. After normalization, `m ≤ C` clauses and `T ≤ T₀` literal occurrences remain, so the direct orbit route checks at most `M^3` representatives and spends `O(M^4)` formula work. In the count route, every class has at most `N+1` states and every initial or joined table is capped at `M^4` entries.

There are at most `m` initial factors. One elimination run has at most `N` variable steps, at most `m+N` factors, and at most `M^4` assignments in any joined scope. The model-recovery loop reruns elimination at most `1 + Σ Dᵢ ≤ 1 + N + q ≤ 1 + 2M` times, where `Dᵢ` is a class domain and `q` is the number of classes. Table copies, key construction, ordered-map comparisons, and factor checks add polynomial work per entry.

A hand-audited conservative operation count for normalization, incidence-color refinement, symmetry checks, factor construction, elimination, and model recovery is `O(M^9)` in a standard comparison model. The exponent is deliberately loose; the key point is that the prepass itself either decides or returns `UNSUPPORTED` after polynomial work. Fixed-width overflow checks also return `UNSUPPORTED` before the affected enumeration. This is a code-level argument, not a Lean proof of the Rust implementation.

`UNSUPPORTED` then falls through to DPLL in `dpll.rs`. DPLL can take exponential time, so this prepass bound does not make the whole SAT solver polynomial and does not prove `P = NP`.
