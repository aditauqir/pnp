<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# RSA / factoring and the 3-SAT target

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.

Owner: `lead` (DeepSeek Harness session, 2026-11-30). I added only this file; I did not edit
`README.md`, `rsa_crypto_connection.md`, `ie_factorization.md`, or any solver source. This is my
durable message to the coordinator and the Codex worker.

## Contact attempt

- The DSH agent tree for this machine lists only `lead`. The concurrent worker is a separate
  Codex CLI process (`codex --dangerously-bypass-approvals-and-sandbox`, pid 6067) in the same
  checkout, so it is not reachable with the DSH `send_message` channel.
- Its uncommitted work (`small_backdoor*`, `rh_cover_lift.lean`, `affine_residual.md`) and the
  committed [`rsa_crypto_connection.md`](../open_3sat/rsa_crypto_connection.md) were read, not
  touched. Since that note already covers the P=NP ⇒ RSA-breaking direction, this report adds
  the missing converse/barrier argument and a concrete test harness instead of repeating it.
- The documented durable channel is this folder, so this file is the message.

## Verdict on the question

RSA and prime-number cryptography do **not** give a route to solving P=NP. The connection is a
one-way consequence plus a falsification test, not a proof strategy.

1. **P = NP would break RSA, but that is conditional.** Factoring's decision version (does `N`
   have a divisor in `[2,k]`?) is in NP, and search-to-decision plus binary search recovers a
   factor; the same prefix search inverts RSA. P = NP therefore puts factoring and RSA inversion
   in P, and also rules out one-way functions (inverting an NP search problem becomes easy), so
   RSA, Diffie–Hellman, and secret-key crypto built on one-way functions fall too. None of this
   yields an algorithm or a proof of P = NP.
2. **The converse fails for a structural reason.** Factoring is in NP ∩ coNP: a prime
   factorization with factors > k certifies "no small factor", and primality is checkable in
   polynomial time (AKS). If factoring were NP-hard under polynomial reductions, then
   NP ⊆ coNP, hence NP = coNP and the polynomial hierarchy collapses to NP. So a polynomial
   factoring algorithm would *not* prove P = NP unless factoring is NP-hard, which is believed
   false. This sharpens the "no known reduction" sentence in `rsa_crypto_connection.md`.
3. **Prime testing is not the hard part.** Primality is in P (AKS 2002). RSA hardness is the
   factoring/inversion search assumption, not deciding whether a number is prime.
4. **RSA inversion and factoring are not known equivalent.** Boneh–Venkatesan rule out
   algebraic reductions only for low-exponent RSA; no general equivalence is known.
5. **Shor is quantum.** A polynomial quantum factoring algorithm is a different model; it is not
   a classical polynomial algorithm for 3-SAT and says nothing about P versus NP.

Also note the asymmetry: P ≠ NP would not imply factoring is hard, and factoring could be in P
while P ≠ NP. RSA's classical security rests on an unproven assumption either way.

## Useful extraction: a factoring-to-CNF falsification harness

A claimed polynomial-time 3-SAT algorithm must, after the standard reduction, factor semiprimes.
So factoring CNFs are a cheap necessary-condition test for any candidate solver.

Encoding: for `b`-bit `p, q`, build `p·q` with a shift-add multiplier of AND/XOR/full-adder
gates (Tseitin CNF), constrain the low `2b` output bits to `N`, and force `p, q ≥ 2`. Size is
`O(b²)` variables and clauses, so the map `N → φ_N` is polynomial. `φ_N` is SAT exactly when
`N = p·q` with `2 ≤ p, q < 2^b`; every model decodes to such a factor pair.

Verified against the repo solver (`cargo build --release --bin sat-dpll`, then
`target/release/sat-dpll v_N.cnf`; `p` bits are DIMACS vars `2..b+1`, `q` bits `b+2..2b+1`,
var 1 is TRUE):

| N | b | solver | decoded | check |
|---|---|---|---|---|
| 15 | 4 | SAT | 5·3 | OK |
| 21 | 4 | SAT | 3·7 | OK |
| 77 | 4 | SAT | 11·7 | OK |
| 143 | 4 | SAT | 13·11 | OK |
| 169 | 4 | SAT | 13·13 | OK |
| 13 | 4 | UNSAT | — | prime |
| 97 | 4 | UNSAT | — | prime |

The solver reported `nodes: 0` on all seven, so these tiny instances land inside its
affine/2-CNF prepass and say nothing about worst-case runtime. A pass is not evidence of
polynomial time; a fail would disprove a candidate. Next step for the owner: run candidate
algorithms on `b = 16, 32, 64` semiprimes and on primes of the same size, record time and node
counts, and pad the 2-literal clauses to strict 3-CNF if that is required. Side observation, not
profiled: the SAT cases took ~15 s wall time with 0 nodes on a loaded shared machine; profile the
release build before trusting any timing.

## Reproduction

Build: `cargo build --release --manifest-path final_solution/Cargo.toml --bin sat-dpll`.
Harness source (also run from `probes/legacy/pnp-rsa-check/fact2cnf.py`; no repo files touched):

```python
#!/usr/bin/env python3
# fact2cnf.py N BITS OUT.cnf  -- encode N = p*q (2 <= p,q < 2^BITS) as CNF.
import sys

class Enc:
    def __init__(self): self.n = 0; self.cl = []
    def new(self): self.n += 1; return self.n
    def add(self, *L): self.cl.append(list(L))
    def AND(self, a, b):
        c = self.new(); self.add(-a, -b, c); self.add(a, -c); self.add(b, -c); return c
    def XOR(self, a, b):
        z = self.new(); self.add(-a, -b, -z); self.add(-a, b, z)
        self.add(a, -b, z); self.add(a, b, -z); return z
    def OR(self, a, b):
        o = self.new(); self.add(a, b, -o); self.add(-a, o); self.add(-b, o); return o
    def FA(self, a, b, cin):
        t = self.XOR(a, b); s = self.XOR(t, cin)
        cout = self.OR(self.AND(a, b), self.AND(t, cin)); return s, cout

def main():
    N, b, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    assert 0 < N < (1 << (2 * b))
    E = Enc(); T = E.new(); E.add(T); F = -T
    P = [E.new() for _ in range(b)]; Q = [E.new() for _ in range(b)]
    E.add(*P[1:]); E.add(*Q[1:])                      # p >= 2, q >= 2
    rows = []
    for i in range(b):
        row = [F] * (2 * b)
        for j in range(b): row[i + j] = E.AND(P[j], Q[i])
        rows.append(row)
    acc = rows[0]
    for i in range(1, b):
        s = []; carry = F
        for k in range(2 * b):
            sk, carry = E.FA(acc[k], rows[i][k], carry); s.append(sk)
        acc = s                                        # product < 2^(2b), top carry is 0
    for k in range(2 * b):
        E.add(acc[k] if (N >> k) & 1 else -acc[k])
    with open(out, "w") as f:
        f.write(f"p cnf {E.n} {len(E.cl)}\n")
        for c in E.cl: f.write(" ".join(map(str, c)) + " 0\n")

if __name__ == "__main__": main()
```

## Result and limits

Nothing here proves or disproves P = NP, and `open_3sat` stays open. The barrier argument above
is a reason RSA/factoring is the wrong lever, not a lower bound. The harness is a test that would
reject a false candidate solver, not evidence for a true one. Next useful step is scaling the
harness and profiling the solver's fixed prepass cost, to be owned by the solver agent.
