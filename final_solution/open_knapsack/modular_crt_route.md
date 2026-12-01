<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Modular and CRT route

## Exact reduction

Subset sum is a special case of the folder's knapsack decision task: set each item's value equal to its weight, and set both capacity and target to `T`. A yes answer then means some subset sums exactly to `T`.

For positive weights with total `S`, a combined modulus `M > S` has no wraparound: if one subset sum has residue `T mod M`, that sum equals `T` whenever `0 <= T <= S`. Pairwise-coprime moduli can build such an `M` by CRT. The arithmetic values in the residue tuple need only `O(log S)` bits in total, but a direct DP over all joint residues has up to `M` states. Since `S` can be exponential in the input bit length, this is still pseudo-polynomial.

## Independent residues lose the subset

Checking each modulus separately is not exact. Use weights `[60, 43, 45]`, target `100`, and moduli `3, 5, 11`. Their product is `165`, greater than the total weight `148`. No subset sums to `100`, but each separate residue query returns yes:

| Modulus | Target residue | Witness subset | Sum |
|---:|---:|---|---:|
| 3 | 1 | `{60, 43}` | 103 |
| 5 | 0 | `{60, 45}` | 105 |
| 11 | 1 | `{45}` | 45 |

The witnesses differ. A product larger than the sum only guarantees uniqueness when one common subset satisfies the joint congruence. `modular_crt_route.lean` checks the finite collision and proves that equal residues modulo `M` identify equal sums below `M`.

## Joint-state cost

For weights `1, 2, 4, ..., 2^(n-1)`, the total is `S=2^n-1` and every sum from `0` to `S` occurs. Any joint-residue DP using `M>S` therefore has at least `2^n` reachable states. The encoded weights use `n(n+1)/2` bits, so this direct state table is exponential in the binary input length's square root. The Rust probe `probes/legacy/knapsack_crt_probe.rs` checked `n=12` and `n=16`; it found 4,096 and 65,536 distinct joint states respectively.

This rejects the separate-residue test and the direct CRT-state table as general polynomial routes. It does not rule out a compressed method that preserves one shared subset across residues, nor any other lattice or number-theoretic algorithm. Knapsack remains open.
