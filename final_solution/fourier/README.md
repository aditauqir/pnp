<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Fourier companion to the hardness-magnification formalization

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under the GNU Affero General
Public License, version 3.

## (a) What this is, and its honest status

This folder is the **complex-numbers / Fourier angle** on the P=NP research
repo. It contains three artifacts:

| file | what it is |
|---|---|
| `fourier.lean` | Core + Std Lean 4.36 formalization of the Gaussian integers ℤ[i], the 4-point DFT matrix over ℤ[i], its two unitarity identities, the Walsh–Hadamard N=2/N=4 cases, and the DFT round trip on the four delta signals |
| `fourier_probe.rs` | deterministic Rust probe: complex DFT and Walsh spectra of all 2^16 four-variable Boolean functions, cross-correlated with the exact circuit size `R(f)` from `final_solution/magnification/mcsp_probe.rs` |
| `README.md` | this document |

**Sign convention.** The Lean DFT matrix takes the *positive* exponent,
`F j k = i^(j·k) = e^{+2πi jk/4}` (`fourier.lean:124`) — the inverse-DFT
convention — while the Rust probe's twiddles take the *negative* exponent
`e^{-2πi kr/N}` (`fourier_probe.rs:74`), the standard forward-DFT convention.
The two are complex conjugates of one another (equivalently, inverses up to
the `N = 4` normalisation), so they are the same transform up to that sign.
All the verified identities — unitarity `FᴴF = FFᴴ = 4I`, the delta round
trip, Parseval, and `Walsh == naive` — are independent of the sign choice and
hold under either convention.

**Status:** this does **not** prove any MCSP lower bound, and it does not
establish P ≠ NP. It does not even prove that spectral concentration *implies*
circuit size. What it does:

- gives an exact-arithmetic, axiom-audited Lean skeleton for the DFT over ℤ[i]
  (the algebraic structure that underlies Fourier-analytic arguments); and
- measures, exhaustively in the small N=16 regime, how several normalized
  spectral quantities co-vary with an exactly computed circuit-size proxy.

The empirical finding is deliberately modest: the two simplest normalized
measures (non-DC energy fraction `V`, largest-coefficient fraction `Wmax`) are
**exactly determined by the Hamming weight** of the 0/1 truth table, while the
shape measures `L1/sqrt(E)` (collective-norm ratio) and `K` (fourth-moment
concentration) do vary with the function and show only **weak** Pearson
correlation with circuit size (`+0.0948` and `−0.0692`). See section (c).

## (b) Four complex-number programs in complexity theory

1. **Fourier / polynomial method for MCSP lower bounds.** Hirahara–Santhanam
   (CCC 2017, [doi:10.4230/LIPIcs.CCC.2017.7](https://doi.org/10.4230/LIPIcs.CCC.2017.7))
   proved that MCSP requires de Morgan formulae of size `N^{2-o(1)}` using
   pseudorandom restrictions (Impagliazzo–Meka–Zuckerman). The paper explicitly
   notes that *the polynomial method does not appear directly applicable* to
   MCSP — a documented barrier that this folder does not claim to break.
   Cheraghchi–Kabanets–Lu–Myrisiotis (ICALP 2019,
   [doi:10.4230/LIPIcs.ICALP.2019.39](https://doi.org/10.4230/LIPIcs.ICALP.2019.39),
   full version ECCC TR19-022) improved this via **local PRGs** to
   `N^3 / 2^{O(log^{2/3} N)}` for de Morgan formulae and
   `N^2 / 2^{O(sqrt(log N))}` for formulae over an arbitrary basis (and general
   branching programs). Both are Fourier/restriction-flavoured arguments over
   the Fourier expansion of Boolean functions; our 16-point DFT and Walsh
   probe is a toy instance of the same spectral viewpoint, not an instance of
   those theorems.

2. **Geometric Complexity Theory.** Mulmuley–Sohoni (SIAM J. Comput. 2001)
   proposed separating the orbit closures of the determinant and the padded
   permanent over **ℂ** by representation-theoretic obstructions — an
   algebraic-geometric route to `VP ≠ VNP`. Grochow (*Unifying Known Lower
   Bounds via Geometric Complexity Theory*, computational complexity 24
   (2015), 393–475) showed that most classical algebraic lower bounds fit the
   same obstruction framework. Bürgisser–Ikenmeyer–Panova (*No occurrence
   obstructions in geometric complexity theory*, J. AMS 32 (2019), 163–193)
   then proved that the simplest (occurrence) obstructions cannot work;
   multiplicity obstructions remain open. Complex numbers are essential here:
   the orbit closures and their coordinate rings are over ℂ.

3. **Nullstellensatz and polynomial identity testing over ℂ.** Hilbert's
   Nullstellensatz underlies algebraic proof systems (Nullstellensatz/Polynomial
   Calculus) for refuting unsatisfiable systems, and PIT asks whether an
   arithmetic circuit computes the zero polynomial over ℂ (equivalently,
   whether a point is in a variety). The Schwartz–Zippel and
   depth-reduction/identity-testing machinery is inherently complex-algebraic;
   it is the other main route by which ℂ enters lower bounds. Our ℤ[i]
   formalization is the discrete integer subring of ℂ where exact Fourier
   identities live, not a Nullstellensatz formalization.

4. **Quantum amplitudes.** Quantum computation is linear algebra over ℂ with
   unit-norm amplitudes; the Walsh–Hadamard gate and the Fourier transform
   over `ℤ_2^n` (and general abelian groups) are core primitives — Shor's
   algorithm uses exactly the DFT, and the H/spike structure we see for parity4
   is the textbook `|0...0⟩ ↔ parity` Fourier pair. This connection is
   conceptual: nothing here models a quantum machine.

## (c) Probe results (actual stdout, GNU build, 2026-12-05)

```
dijkstra done in 2.06s
Walsh fast == naive on 6 spot tables: OK
DFT conjugate symmetry on parity4: OK
max relative Parseval error, Walsh  (65536 fns): 0.000e0
max relative Parseval error, DFT 0/1 (65536 fns): 6.459e-16

spectral measures by circuit size R (means over all 65536 functions):
 R | count |    V    | L1/sqrtE |    K    |  Wmax
 0 |     6 | 0.3333 |  1.4099  | 0.4258 | 0.5000
 1 |    16 | 0.5000 |  2.2439  | 0.3825 | 0.5000
 2 |    68 | 0.5000 |  2.5159  | 0.3711 | 0.5000
 3 |   228 | 0.5000 |  2.7517  | 0.3621 | 0.5000
 4 |   568 | 0.5000 |  2.9008  | 0.3433 | 0.5000
 5 |  1368 | 0.5000 |  2.9977  | 0.3211 | 0.5000
 6 |  3060 | 0.5000 |  3.0428  | 0.3191 | 0.5000
 7 |  4702 | 0.5000 |  3.0676  | 0.3126 | 0.5000
 8 |  7228 | 0.5000 |  3.1014  | 0.2994 | 0.5000
 9 |  9506 | 0.5000 |  3.1203  | 0.2997 | 0.5000
10 | 10626 | 0.5000 |  3.1252  | 0.2981 | 0.5000
11 |  7894 | 0.5000 |  3.1360  | 0.2932 | 0.5000
12 |  7652 | 0.5000 |  3.1373  | 0.2920 | 0.5000
13 |  6128 | 0.5000 |  3.1202  | 0.2944 | 0.5000
14 |  3736 | 0.5000 |  3.0993  | 0.2931 | 0.5000
15 |  1428 | 0.5000 |  3.0987  | 0.2927 | 0.5000
16 |   908 | 0.5000 |  3.0893  | 0.2935 | 0.5000
17 |   318 | 0.5000 |  3.0949  | 0.2945 | 0.5000
18 |    36 | 0.5000 |  2.9612  | 0.2982 | 0.5000
19 |    60 | 0.5000 |  2.9117  | 0.2932 | 0.5000

Pearson correlation with circuit size R:
  V      : +0.0005
  L1/sqrtE: +0.0948
  K      : -0.0692
  Wmax   : +0.0000

highlighted functions (top-3 frequencies by |X_k|):
  parity4      table 0x6996 R=18 weight= 8 V=0.5000 L1r=2.439 K=0.3047 Wmax=0.5000
      DFT k= 0  |X_k|=  8.0000  |X_k|^2/E=0.5000
      DFT k=11  |X_k|=  4.3455  |X_k|^2/E=0.1475
      DFT k= 5  |X_k|=  4.3455  |X_k|^2/E=0.1475
      Walsh top-3:  k=15 W= 16  k= 0 W=  0  k= 1 W=  0
  majority4    table 0xFEE8 R= 7 weight=11 V=0.3125 L1r=2.774 K=0.4830 Wmax=0.6875
      DFT k= 0  |X_k|= 11.0000  |X_k|^2/E=0.6875
      DFT k= 8  |X_k|=  3.0000  |X_k|^2/E=0.0511
      DFT k= 1  |X_k|=  2.6509  |X_k|^2/E=0.0399
      Walsh top-3:  k= 0 W=  6  k= 1 W=  6  k= 2 W=  6
  hardest      table 0x29D6 R=19 weight= 8 V=0.5000 L1r=2.635 K=0.2891 Wmax=0.5000
      DFT k= 0  |X_k|=  8.0000  |X_k|^2/E=0.5000
      DFT k= 9  |X_k|=  3.6368  |X_k|^2/E=0.1033
      DFT k= 7  |X_k|=  3.6368  |X_k|^2/E=0.1033
      Walsh top-3:  k=15 W= 12  k= 8 W=  4  k= 9 W=  4

total elapsed: 2.07s
```

**Reading the table.** For the 0/1 encoding let `S = Σ_r f(r)` (the weight).
Then `X(0) = S` and Parseval gives `E = Σ_k |X_k|² = 16·S`, so
`V = 1 − S/16` and `Wmax = S/16` *exactly*; this is why the `V` and `Wmax`
columns are constant 0.5000 for the (overwhelmingly balanced) higher buckets.
Those two measures carry no information beyond weight. The nontrivial shape
measures are `L1/sqrt(E)` and `K`; their correlations with `R` are weak and
non-monotone at the top end (both turn around near `R = 11–12`). The Walsh
highlight does show the expected textbook concentration:
`parity4` has a single spike `W(15) = 16` (all-or-nothing at the all-ones
frequency), while `majority4` spreads its ±1 mass over low frequencies.
The hardest table `0x29D6` has `R = 19` and only partial Walsh concentration.

The circuit-size proxy `R(f)` is the same concatenation-model upper bound used
by `magnification/mcsp_probe.rs` (`R(const)=R(var)=0`, `R(¬f)=R(f)+1`,
`R(f⊙g)=R(f)+R(g)+1`); it may overestimate the true optimised circuit size when
gate sharing is possible.

## (d) How to rebuild and run

From `E:\Coding Sam\Research\pnp` (PowerShell):

```powershell
# Lean: Core + Std only, toolchain 4.36.0 via elan (do NOT use `stable`)
$env:Path = "$env:USERPROFILE\.elan\bin;" + $env:Path
lean "final_solution\fourier\fourier.lean" 2>&1 | Out-String -Width 250
```

Expected tail of the Lean output (axiom audit — no `sorryAx`, no custom axioms):

```
'i_mul_i' does not depend on any axioms
'fourier_orthogonality' depends on axioms: [propext, Quot.sound]
'fourier_orthogonality_dual' depends on axioms: [propext, Quot.sound]
'H2_mul_H2' depends on axioms: [propext, Quot.sound]
'H4_mul_H4' depends on axioms: [propext, Quot.sound]
'dft_delta_roundtrip' depends on axioms: [propext, Quot.sound]
```

```powershell
# Rust: the default MSVC toolchain has NO linker here; use the GNU one.
Set-Location "E:\Coding Sam\Research\pnp\final_solution\fourier"
rustup run stable-x86_64-pc-windows-gnu rustc -O fourier_probe.rs -o fourier_probe.exe
.\fourier_probe.exe
Remove-Item .\fourier_probe.exe    # the .exe is a build artifact, not source
```

Quirk: `lean`, `rustc` and git write progress to stderr, so PowerShell may show
`NativeCommandError` and a nonzero exit code even on success. Judge by the
printed output. Runtime is about 2 s (Dijkstra ≈ 2 s; the 16-point transforms
over all 65536 tables are negligible with precomputed twiddles). No randomness
is used.

## (e) Connection to `final_solution/magnification/`

`magnification/magnification.lean` formalizes the circuit model, the MCSP
predicate, the NP verifier and the one-tape hardness-magnification theorem
(under the cited assumptions A1/A2). Its **open core** is the mildly-superlinear
MCSP lower bound: a lower bound for `MCSP[2^{βn}]` against `N^{1.01}` algorithms
would give `P ≠ NP`. That is exactly the terrain where HS17 and CKLM live —
Fourier/pseudorandom-restriction and local-PRG lower bounds for MCSP against
restricted models. This folder supplies:

- the exact ℤ[i] DFT orthogonality algebra (`FᴴF = FFᴴ = 4I`) that any
  Fourier-based transfer would need in integer-exact form; and
- an empirical measurement of whether spectral concentration tracks circuit
  size at all in the N=16 regime where exact sizes are computable.

The answer at N=16 is: *not much* — correlations are below 0.1. This is a
small-N datum, not evidence about the asymptotic regime of HS17/CKLM; it is
recorded here so that the Fourier angle is documented honestly alongside the
magnification skeleton rather than being presented as a proof of its open core.
