<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Review: 50-digit RSA-style probe

## Recommended experiment

Use a reproducible, balanced semiprime `N = p*q`, with distinct 25-digit primes `p` and `q`, chosen so `N` has exactly 50 decimal digits. Record the factors as ground truth. The heuristic should test divisibility by every prime in a documented candidate set, such as all primes up to a fixed bound `B`. Report the bound and count of candidates. Do not quietly include either hidden factor in that set.

For a positive control, separately append `p` to a copy of the search list and show that the same routine returns it. Label that result as an injected-factor check: it confirms the divisibility code, not a way to discover unknown factors.

## Expected result and meaning

With random balanced factors around `10^24`, a small-prime table should find no factor: both true factors exceed the table's bound. The no-hit outcome is expected and is useful for showing the heuristic's limit. A table of known primes only helps when a factor is already in that table or is smaller than its search bound.

If the routine scans all primes through `B`, its cost is about `π(B)` big-integer remainder checks, each polynomial in the bit length of `N`. Taking `B` up to `sqrt(N)` would cover every possible smallest factor, but that bound is exponential in the input bit length. A single 50-digit sample, whether found or not, cannot establish a polynomial-time factoring method or prove `P = NP`.

## Rust and Lean split

Rust can generate or read the fixed target, search the explicit candidate list, and emit the candidate, quotient, remainder, and number of checks. Use exact integer arithmetic and a fixed seed/list so the probe can be repeated. Compare any returned divisor against the recorded factors.

Lean can check the exact identity `N = p*q`, that a reported divisor divides `N`, and that every candidate in a finite recorded list fails to divide `N` when the search reports no hit. This is a good arithmetic check. To call `p` and `q` proven primes, Lean needs primality proofs or proof certificates (for example, a recursively checkable Pocklington certificate). A probable-prime test in Rust alone is not a Lean proof of primality. Without such certificates, call the input a probable-prime product, not a formally certified semiprime.

## Recommendation

Run the bounded known-prime search and the injected-factor positive control. Keep the result as a factoring probe, not an NP-complete result: integer factoring is in NP but is not known to be NP-complete. The next useful comparison is another factoring method on the same target, with its runtime and exact verification recorded; it still would not imply a general polynomial SAT solver.
