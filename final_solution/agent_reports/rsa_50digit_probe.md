<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# 50-digit semiprime trial test

We used a bounded known-prime table to factor two reproducible 50-digit products. The factors were screened with `openssl prime -checks 64`; this is a probable-prime check, not a formal proof for the large factors.

| Input | Trial result with primes through 10,000 | Match |
| --- | --- | --- |
| `9973 × 8758655229394400098537223077203283479986149777` | Found `9973`, then checked the exact quotient | Yes |
| `7742593561498641194136629 × 8985575342160223790208661` | No hit among 1,229 primes | No |

The Rust probe [`rsa_50digit_known_prime_probe.rs`](../open_3sat/rsa_50digit_known_prime_probe.rs) builds each decimal product, runs trial division, and checks any returned divisor and quotient against the planted factors. It uses no big-number dependency. The first case is a small-factor control. The second is the balanced test.

Lean checks that both products are 50 digits, the factors multiply to the stated values, and the balanced product has no divisor from 2 through 10,000. It also checks the planted small factor is not divisible by any integer from 2 through 99. The Lean file does not prove the large factors are prime.

This only tests trial division by a small prime table. Its failure on the balanced input is expected. It is a factoring experiment, not an NP-complete reduction, a cryptographic break, or a general SAT algorithm. It gives no P=NP proof.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
