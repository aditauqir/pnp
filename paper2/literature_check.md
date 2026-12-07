<!-- Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0 (GNU Affero General Public License, version 3). -->

# Literature proofread of `paper1/IEEE_magnification.tex` (Task A)

Scope: claim-level accuracy of every bibliography item and every in-text citation claim in the
4-page IEEE manuscript, plus an internal-consistency pass against `paper1/magnification.lean`,
`paper1/obligations.md`, `paper1/statement.md` and the Rust probe notes. No Lean compilation was
performed; source files were read only. All web checks were run on 2026-12-07.

## Summary

| Category | Count | CONFIRMED | MINOR-ERROR | WRONG | UNVERIFIED-BY-WEB |
|---|---:|---:|---:|---:|---:|
| Bibliography items (`thebibliography`, 11) | 11 | 6 | 1 | 2 | 2 |
| In-text citation / mathematical claims audited | 17 | 13 | 1 | 2 | 1 |

**Headline finding.** The bibliography is almost entirely real and correctly dated, but the
central A2 attribution is wrong: **Lemma 10 of Cheraghchi–Hirahara–Myrisiotis–Yoshida states
`O(N · poly(t(N)))`, not `N · updateTime`**, and the simulated machine has an *additional
one-way read-only input tape*, unlike Paper 1's single-tape `OTM`. Thm 59's proof writes
`N · p(s(n))` only after informally absorbing the polynomial overhead into `p`. Two smaller
errors: the `seidler23` entry misstates author/title/year/table, and the manuscript's n=4
"published" formula row is the repository's own enumeration, not a published table. The `pich`
and `saarinen` entries could not be resolved on the web.

### Bibliography verdict table

| Key | Work | Verdict (claim-level) | Evidence | Fix needed? |
|---|---|---|---|---|
| `clay` | CMI P vs NP page | CONFIRMED | https://www.claymath.org/millennium/p-vs-np/ (live, "Unsolved") | no |
| `cook2000` | Cook, "The P versus NP Problem", MPP 2006, pp. 87–104 | CONFIRMED | Clay `MPPc.pdf` TOC (Cook p. 87); doi-free; https://claymath.org/library/monographs/MPPc.pdf; also https://claymath.org/wp-content/uploads/2022/06/pvsnp.pdf | no (key year 2000 vs entry 2006 is cosmetic) |
| `os18` | Oliveira–Santhanam, FOCS 2018, pp. 65–76 | CONFIRMED | doi 10.1109/FOCS.2018.00016; https://ieee-focs.org/FOCS-2018-Papers/pdfs/59f065.pdf; ECCC TR18-139 | no |
| `mmw19` | McKay–Murray–Williams, STOC 2019, pp. 1215–1225 | CONFIRMED | doi 10.1145/3313276.3316396; https://people.csail.mit.edu/rrw/MCSP-MKTP-stoc19.pdf (Thms 1.2–1.3 verified verbatim) | no |
| `onetape22` | Cheraghchi et al., ToCS 68(4):868–899 (2024) | **WRONG** (attributed A2 bound) | doi 10.1007/s00224-022-10113-9; https://link.springer.com/article/10.1007/s00224-022-10113-9; STACS 2021 https://drops.dagstuhl.de/storage/00lipics/lipics-vol187-stacs2021/LIPIcs.STACS.2021.23/LIPIcs.STACS.2021.23.pdf | **yes** — see §6.1 |
| `ops21` | Oliveira–Pich–Santhanam, ToC 17(11):1–38 (2021) | CONFIRMED | doi 10.4086/toc.2021.v017a011; https://theoryofcomputing.org/articles/v017a011/bibtex.txt | no |
| `pich` | "Feasible complexity theory", research statement, 2026 | UNVERIFIED-BY-WEB | J. Pich is real (https://users.ox.ac.uk/~coml0742; statements 2021/2023/2024); no 2026 document with this title found | **yes** — §6.4 |
| `choprs` | Chen et al., ITCS 2020 / JACM 69(4):25 (2022) | CONFIRMED | doi 10.1145/3538391; ITCS pdf https://drops.dagstuhl.de/storage/00lipics/lipics-vol151-itcs2020/LIPIcs.ITCS.2020.70/LIPIcs.ITCS.2020.70.pdf (Thm 2(B4O) verified) | no |
| `knuth4a` | Knuth, TAOCP 4A §7.1.2 | MINOR-ERROR (attributed n=4 table) | Book real; its 4-input combinational row is 10/60/456/2474/10624/24184/**25008/2720** (reproduced as Table I of Msoeken–Wille, ISMVL 2017, doi 10.1109/ISMVL.2017.44) | **yes** — §6.2 |
| `saarinen` | "Circuit complexity of Boolean functions with four inputs", 2006 | UNVERIFIED-BY-WEB | No hit in web search / DBLP-style queries; numerous unrelated Saarinens (cryptography) | **yes** — delete — §6.3 |
| `seidler23` | "Exact circuit sizes for four-input Boolean functions", 2023, Table 4 | **WRONG** (author/title/year/numbers) | Real source: B. A. Seidler, *Minimal Circuits for Boolean Functions of Few Variables*, 2022, https://sites.math.rutgers.edu/~bas312/Research/slp/SLP.pdf, Table 4: n=3 `8 30 114 80 24`, n=4 `10 60 456 2474 10624 24184 24784 2944` | **yes** — §6.5 |

### In-text claim table

| # | Claim (manuscript location) | Attributed to | Verdict |
|---:|---|---|---|
| 1 | P = poly-time, NP = poly certs checked in poly time (§1) | `cook2000` | CONFIRMED |
| 2 | P vs NP is an unsolved Clay problem (§1) | `clay` | CONFIRMED |
| 3 | Hardness magnification: weak lower bound ⇒ strong separation (§1–2) | `os18` | CONFIRMED |
| 4 | OS18 "made it work for natural problems" (§2) | `os18` | CONFIRMED |
| 5 | MMW proved compression magnification (§2) | `mmw19` | CONFIRMED |
| 6 | A1: streaming under P=NP, "Thms 1.2–1.3 with PH collapse and a poly-leveling argument" (§2, §5) | `mmw19`, `os18` §2 | CONFIRMED (theorem level); "poly-leveling" wording unverified |
| 7 | "the same shape appears in OS18 §2" (§2) | `os18` §2 | CONFIRMED (vague but defensible: §2 is formula magnification, not streaming) |
| 8 | Pich's feasible-complexity program "motivated this lane" (§2) | `pich` | UNVERIFIED-BY-WEB |
| 9 | A2: "Lemma 10 and appendix A (Thm 59), which state the bound as N·updateTime" (§2, §5) | `onetape22` | **WRONG** |
| 10 | The N^{1.01} corollary is Thm 59 (bibitem) / "barely superlinear one-tape LB" | `onetape22` | CONFIRMED |
| 11 | Locality barrier: fan-in N^ε, SIZE3 ≤ N^{2−ε}, adaptivity o(log N/log log N) (§8) | `choprs` | CONFIRMED (Thm 2(B4O) verbatim) |
| 12 | n=3 `8 30 114 80 24` validated (§7) | `knuth4a`, `saarinen`, `seidler23` | CONFIRMED (specifically Seidler Table 4) |
| 13 | n=4 `10 60 456 2474 10624 24184 24640 3088` = "published exact counts" (§7) | `knuth4a`, `saarinen`, `seidler23` | MINOR-ERROR (first 6 entries published; last 2 are the repo's own enumeration) |
| 14 | "leaves = gates + 1" reconciles probe and published counts (§3, §7) | internal | CONFIRMED (label convention) |
| 15 | "P=NP produces a one-tape N^{1.01} algorithm for MCSP **at every b≥4**" (§2) | internal vs Lean | **WRONG** (Lean proves ∃ b, not ∀ b) |
| 16 | 16 satisfiers all fail at intended fields; axiom profile (§4–6) | internal | CONFIRMED (`obligations.md` §6, `Smoke.lean` profile in BRIEF §1) |
| 17 | Watermark/AGPLv3 and 3 exact 4-input witnesses / 1 LUT each (§7, tex header) | internal | CONFIRMED (tex lines 1–2, 11–27; `witnesses/README.md` lines 35–37, 105) |

## 3. Verification detail — bibliography items

### `clay` — CONFIRMED
The URL resolves. The live page labels P vs NP "Unsolved" and states Cook and Levin formulated it
in 1971. Access date Dec. 6, 2026 is consistent with the manuscript date. Evidence:
https://www.claymath.org/millennium/p-vs-np/.

### `cook2000` — CONFIRMED
`The Millennium Prize Problems` (AMS, 2006) TOC lists "The P versus NP Problem — Stephen Cook 87";
the next essay (Bombieri) starts at 107, and independent bibliographies (Kapron, *Logic, Automata,
and Computational Complexity*, 2023; arXiv:2209.15410) give pp. 87–104. The official problem
description is also mirrored at https://claymath.org/wp-content/uploads/2022/06/pvsnp.pdf.
The definition attributed in §1 (NP = poly-size certificates checkable in poly time) is exactly
Cook's opening definition. Minor cosmetic point: key `cook2000` vs entry year 2006 (the essay was
written in 2000); not an error.

### `os18` — CONFIRMED
DOI 10.1109/FOCS.2018.00016 resolves; paper pp. 65–76; abstract explicitly says "we term this
phenomenon hardness magnification" for several natural problems. ECCC TR18-139 is the preprint.
§2 of that paper is "Magnification for (α,β)-MCSP" (formula magnification, Lemma 11), so the
manuscript's "the same shape appears in §2" is true only at the level of the implication pattern —
not as a source for the streaming construction. No fix required, but the phrase could be sharpened
to "the same weak-to-strong implication pattern".

### `mmw19` — CONFIRMED
DOI 10.1145/3313276.3316396; STOC '19 pp. 1215–1225; authors Dylan M. McKay, Cody D. Murray,
R. Ryan Williams. Verified verbatim from the PDF:

- Theorem 1.2: "Let s(n) ≥ n ... time constructible ... There is a (one-pass) streaming algorithm
  for search-MCSP^A[s(n)] on 2^n-bit inputs running in 2^n·Õ(s(n)) time with Õ(s(n)^2) update time
  and Õ(s(n)) space, using an oracle for Σ₃SAT^A with queries of length Õ(s(n))."
- Theorem 1.3: "If there is some time-constructible s(n) ≥ n and an A ∈ PH such that search-
  MCSP^A[s(n)] is not solvable by a poly(s(n))-space streaming algorithm with poly(s(n)) update
  time, then P ≠ NP."
- §5 proof: "Suppose P = NP. Then the entire polynomial hierarchy collapses ..."

So A1 (uniform polynomial `c, d` before `s` is chosen, update time ≤ c(s+1)^d) is a reasonable
polynomial re-parameterization of Thm 1.2 + collapse. The phrase "poly-leveling argument" does not
appear in the paper (grep: no "leveling"); it is an informal name for the standard uniformity
renaming. MINOR wording note only, not a citation error.

### `onetape22` — bibliographic metadata CONFIRMED, attributed bound **WRONG**
Metadata all check out: doi 10.1007/s00224-022-10113-9, ToCS vol. 68, pp. 868–899 (2024),
published online 27 Dec 2022; STACS 2021 version (LIPIcs 23, doi 10.4230/LIPIcs.STACS.2021.23);
authors Cheraghchi, Hirahara, Myrisiotis, Yoshida. The journal indeed contains "Lemma 10" and
"Appendix A: Theorem 59"; the "journal version's numbering" note is accurate. Thm 59 is exactly
the N^{1.01} corollary: "There exists a constant μ > 0 such that, if MCSP[2^{μn}] is not in
DTIME₁[N^{1.01}], then P≠NP."

But the A2 attribution is wrong in two ways:

1. **Bound.** Lemma 10 (STACS 2021, line 439; journal Lemma 10) reads: "Any one-pass streaming
   algorithm with t(N) update time, on inputs of length N, can be simulated by a one-tape Turing
   machine with a one-way read-only input tape running in time **O(N · poly(t(N)))**." Its proof
   explicitly charges `N · (poly(t(N)))² = N · poly(t(N))` for the one-tape simulation. The
   manuscript's "which state the bound as N·updateTime; simulation overhead is absorbed into the
   update time by that convention" is **not** what Lemma 10 states. Thm 59's proof writes
   `N · p(s(n))` only because the polynomial overhead is informally re-absorbed into the name `p`.
2. **Machine model.** `DTIME₁` is defined in the source as "a Turing machine equipped with a
   one-way read-only input tape and a two-way read/write work tape". Paper 1's `OTM` has a single
   tape (`tape : Nat → Bool`) loaded with the truth table, no separate read-only input tape and no
   second work tape. So the cited upper-bound simulation is for a *stronger* machine; it does not
   literally realize the formalized A2. This is a formalization gap, not merely a wording issue.

Verdict: **WRONG** at claim level. Fix in §6.1.

### `ops21` — CONFIRMED
Theory of Computing, Volume 17 (11), 2021, pp. 1–38; doi 10.4086/toc.2021.v017a011; preliminary
version CCC 2019, pp. 27:1–27:29. Exact match with the bibitem.

### `pich` — UNVERIFIED-BY-WEB
Ján Pich is a real researcher (Oxford/Warwick; https://users.ox.ac.uk/~coml0742), with research
statements dated October 2021, 2023 and 2024 at `users.ox.ac.uk/~coml0742/RS*.pdf`, a PhD thesis
*Complexity Theory in Feasible Mathematics* (Charles University, 2014), and a course "Bounded
Arithmetic and Feasible Complexity Theory". But **no 2026 research statement titled "Feasible
complexity theory"** was found. The bibitem's "cited in the repository's route file" is an
internal pointer (`P=NP.txt` line 100 does mention "Pich's 2026 research statement"), not a
citable publication. Treat as unverifiable as written. Fix in §6.4.

### `choprs` — CONFIRMED
ITCS 2020 (LIPIcs 70) and J. ACM 69(4), Article 25, August 2022, 49 pages, doi 10.1145/3538391.
Verified against Theorem 2(B4O) of the ITCS paper: "... MCSP[n^c, 2^{ε/α·n}] cannot be computed
by oracle formulas F with **SIZE₃(F) ≤ N^{2−ε} and adaptivity o(log N / log log N)**", and (B1O):
"MCSP[...] ∈ Formula-O-XOR[N^{1.01}] ... every oracle gate has fan-in at most **N^ε**". The
manuscript's §8 sentence is an accurate compressed restatement.

### `knuth4a` — book CONFIRMED, attributed table MINOR-ERROR
TAOCP Vol. 4A, §7.1.2 exists and does contain the exact combinational-complexity tables. However
the 4-input row associated with Knuth (and reproduced with attribution "[1] D. E. Knuth" as Table I
of Msoeken–Wille, ISMVL 2017, doi 10.1109/ISMVL.2017.44) is
`10 60 456 2474 10624 24184 25008 2720`, not the manuscript's `... 24640 3088`. The first six
entries agree; the last two are formula (tree) counts computed inside this repository. Fix in §6.2
(note that `final_solution/magnification/probe_results.md` lines 69–72 already admits this:
"the n=4 row is the reviewer's independent enumeration and matches Knuth's circuits through
size 5").

### `saarinen` — UNVERIFIED-BY-WEB
No web hit for a 2006 work with this title/author. Searches covering exact title, author+topic,
DBLP-style and Google-Scholar-style queries returned only unrelated Saarinens (cryptography,
4×4 S-boxes). Treat as a probable fabricated/placeholder citation. Fix: delete.

### `seidler23` — **WRONG** (source real, description wrong)
The real author is **Blair A. Seidler** (not "J. Seidler"); the real preprint is *Minimal Circuits
for Boolean Functions of Few Variables* (2022, Rutgers; the 2023 PhD thesis is *Experimental
Mathematics Techniques for Boolean Functions and Combinatorial Games*). Its Table 4 reads:

```
3  8 30 114 80 24                          256
4  10 60 456 2474 10624 24184 24784 2944   65536
```

Thus the n=3 row attributed to Seidler in the manuscript is correct, but the bibitem's claim that
Seidler Table 4 gives `... 25008/2720` is false (those are Knuth's combinational counts), and the
title/initial/year are wrong. Fix in §6.5.

## 4. In-text claim verification (detail for the non-trivial rows)

- **A1 (§2, §5).** Correct at theorem level: MMW Thm 1.2 constructs the streaming algorithm with
  Σ₃SAT-oracle gates; under P=NP the PH collapses to P, so the oracle calls become polynomial-time
  and the polynomial is fixed before `s` is picked. Note MMW's algorithm solves *search*-MCSP^A;
  Paper 1 formalizes the decision version, which is implied. No correction needed.
- **A2 (§2, §5).** See §3 `onetape22`: WRONG bound and wrong machine model. This is the single
  most consequential claim-level error in the manuscript.
- **Locality barrier (§8).** CONFIRMED verbatim (Thm 2(B4O)).
- **Probe validation (§7).** n=3 CONFIRMED; n=4 first six entries match published tables, but the
  publication-quality claim for `24640/3088` is not supported. The repository's own
  `probe_results.md` labels these as its tree-formula enumeration. Also note the manuscript asserts
  "the published tables count leaves and leaves = gates + 1", so the probe's `≤ 4`-gate set is the
  published `≤ 5`-leaf set — internally coherent labeling, but it cannot make the last two
  formula entries "published".
- **"at every b ≥ 4" (§2).** See §5 below.
- **Witness lane (§7).** Internal check: `witnesses/README.md` lines 35–37 list `MCSP 4 18/19/21 T`
  with `[propext]`-only axiom profiles and one `SB_LUT4` each; the manuscript matches. Rank
  `R = 19` for `0x29d6` also matches `witnesses/README.md` line 121. No external citation involved.

## 5. Internal-consistency pass (manuscript vs Lean source)

| Check | Manuscript | Lean / supporting file | Verdict |
|---|---|---|---|
| `oneTape_magnification` | "compile from PEqualsNP plus A1 and A2" (§4) | line 1077: `∃ b, 4 ≤ b ∧ InOneTape101 (fun n => sRat 1 b n)`; proof calls `mcsp_streaming_under_PNP` + `streaming_to_one_tape` | CONFIRMED |
| `oneTape_magnification_tied` | "execution-tied twin" (§4) | line 1201: same with `InOneTape101Tied`, uses `streaming_to_one_tape_tied` | CONFIRMED |
| Axiom profile | §4 and §5 list exactly `[mcsp_streaming_under_PNP, propext, streaming_to_one_tape, Classical.choice, Quot.sound]` | BRIEF §1 `Smoke.lean` output for tied twin: `[mcsp_streaming_under_PNP, propext, streaming_to_one_tape_tied, Classical.choice, Quot.sound]`; `obligations.md` §2 same | CONFIRMED |
| A1 description | §5: uniform polynomial `c, d`, s chosen after | line 1042–1046 axiom exactly as described | CONFIRMED |
| A2 description | §5: `steps ≤ 2^n * updateTime n`, machine-carrying | line 1058–1062 axiom exactly as described formally — but see §3 `onetape22` for the *source* mismatch | FORMALLY CONFIRMED / MATHEMATICALLY MIS-ATTRIBUTED |
| `sRat` | §3: `max n (2^((a n + (b−1))/b))` | line 681–682: identical | CONFIRMED |
| `N^{1.01}` encoding | §2, §4: 200th powers, `time^200 ≤ C^200 N^202` | `InOneTape101` line 748; 1.01·200 = 202 | CONFIRMED |
| Contrapositive | §Conclusion: no one-tape N^{1.01} algorithm at size 2^{n/b} for **all** b≥4 ⇒ P≠NP | Lean proves `∃ b ≥ 4`; contrapositive is `∀ b ≥ 4, ¬InOneTape101` ⇒ ¬P=NP | CONFIRMED |
| Forward direction | §2: "P=NP produces ... for MCSP **at every b≥4**" | Lean constructs it only at `b = 200 · max d 1` (lines 1079–1091) | **WRONG** — fix §6.6 |
| ~50-word statement | `statement.md`: "if p=np then mcsp at size 2^(n/b) gets a one-tape N^1.01 algorithm ... 16 attacks ... probes match published circuit sizes" | matches abstract/conclusion; "probes match published circuit sizes" is overstated for n=4 (see claim 13) | MINOR-ERROR |
| Notation | N = 2^n, `s`, `b`, `c,d` (A1), `C` (InOneTape101) | consistent across Lean and tex | CONFIRMED |
| Watermark / AGPLv3 | lines 1–2 copyright + AGPL-3.0; lines 11–27 kernel-hook watermark via `tikz` overlay (eso-pic deliberately not used), text "Adi (Noor Tauqir) -- AGPL-3.0" | — | CONFIRMED PRESENT |

## 6. Suggested exact replacement text

### 6.1 A2 source sentence (§2 line 53 and §5 line 78)
Replace
> Source: \cite{onetape22} Lemma 10 and appendix A (Thm 59), which state the bound as
> $N\cdot\mathit{updateTime}$; simulation overhead is absorbed into the update time by that convention.

with
> Source: \cite{onetape22} Lemma 10: a one-pass streaming algorithm with $t(N)$ update time is
> simulated in time $O(N\cdot\mathrm{poly}(t(N)))$ by a Turing machine with a **one-way read-only
> input tape plus a two-way work tape**. Appendix A, Thm 59 applies this with $t = p(s(n))$ and
> writes the bound as $N\cdot p(s(n))$, absorbing the polynomial overhead into the polynomial.
> Paper 1 encodes the $N\cdot\mathit{updateTime}$ form as axiom A2; the cited simulation is for a
> stronger machine model than \texttt{OTM}, so realizing A2 on a single tape is a stated obligation.

Also change §2's "in time $N\cdot t$" to "in time $N\cdot\mathrm{poly}(t)$ (contracted to
$N\cdot t$ in A2's convention)".

### 6.2 n=4 probe claim (§7 line 100)
Replace "The formula oracle reproduces the published exact counts: ... validated against
\cite{knuth4a,saarinen,seidler23}." with:
> The formula oracle reproduces Seidler's published $n=3$ row $8\,30\,114\,80\,24$
> (\cite{seidler23}, Table 4). At $n=4$ the first six entries $10\,60\,456\,2474\,10624\,24184$
> agree with the published combinational-complexity counts; the final $24640/3088$ are this
> repository's own tree-formula enumeration (\texttt{probe\_results.md}), not a published row --
> the published DAG row is $25008/2720$ (\cite{knuth4a}; Table I of \cite{msoeken17}).

Add `\bibitem{msoeken17} N. Msoeken and R. Wille, ``Classifying Functions with Exact Synthesis,''
in \emph{Proc. 22nd IEEE Int. Symp. Multiple-Valued Logic (ISMVL)}, 2017, doi: 10.1109/ISMVL.2017.44.`

### 6.3 `saarinen`
Delete the `\bibitem{saarinen}` entry and every `\cite{saarinen}`; replace with
`\cite{seidler23}` (n=3) and `\cite{knuth4a}` (n=4 DAG row).

### 6.4 `pich`
Replace the 2026 "Feasible complexity theory" entry with:
> \bibitem{pich} J. Pich, \emph{Research statement}, 2024. [Online]. Available:
> \url{https://users.ox.ac.uk/~coml0742/RS2024.pdf}.

Cite it only for Pich's research interests; attribute the magnification program to
`\cite{os18,mmw19,ops21}`. Delete the claim that a 2026 research statement exists.

### 6.5 `seidler23`
Replace with:
> \bibitem{seidler23} B. A. Seidler, ``Minimal Circuits for Boolean Functions of Few Variables,''
> 2022, Table 4. [Online]. Available:
> \url{https://sites.math.rutgers.edu/~bas312/Research/slp/SLP.pdf}. (The same tables appear in
> the author's 2023 PhD thesis, \emph{Experimental Mathematics Techniques for Boolean Functions
> and Combinatorial Games}, Rutgers.) Table 4: $n=3:\ 8/30/114/80/24$;
> $n=4:\ 10/60/456/2474/10624/24184/24784/2944$.

Do **not** attribute `25008/2720` to Seidler; that row is Knuth's.

### 6.6 "every b ≥ 4" (§2 line 53)
Replace "P=NP produces a one-tape $N^{1.01}$ algorithm for MCSP at every $b\ge4$." with
"P=NP produces a one-tape $N^{1.01}$ algorithm for MCSP at the single threshold
$b = 200\cdot\max(d,1)\ge4$." Keep the §Conclusion contrapositive (∀ b≥4) unchanged — it is the
valid contrapositive of the Lean theorem's ∃ b.

### 6.7 Paper 2 attribution note (not a manuscript edit)
For Paper 2's crossing-sequence milestone cite **F. C. Hennie, "One-Tape, Off-Line Turing Machine
Computations," Information and Control 8(6):553–578, 1965, doi 10.1016/S0019-9958(65)90399-2**
(DBLP https://dblp.org/rec/journals/iandc/Hennie65.html), **not 1967**. The IEEE manuscript does
not cite Hennie, so no manuscript correction is required here.

---

Copyright (C) 2026 Adi (Noor Tauqir) — AGPLv3
