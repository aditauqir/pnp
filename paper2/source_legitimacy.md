<!-- Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0 (GNU Affero General Public License, version 3). -->

# Source-legitimacy audit of `paper1/IEEE_magnification.tex` (Task B)

Lens: **anti-hallucinated-citation** — is every cited source real and findable, and are the classic
attributions correct? Web checks run 2026-12-07 against arxiv.org, dx.doi.org / publisher pages,
DBLP, Clay, Springer, ACM, Theory of Computing and Rutgers/Oxford author pages. PDFs were resolved
and text-extracted locally where a landing page was paywalled. No file outside `paper2/` was
modified; no git operations were performed.

## Summary

| Verdict | Count | Items |
|---|---:|---|
| REAL-RESOLVED | 7 | `clay`, `cook2000`, `os18`, `mmw19`, `ops21`, `choprs`, `knuth4a` |
| MIS-ATTRIBUTED | 2 | `onetape22` (A2 bound + machine model), `seidler23` (author/title/year/table) |
| REAL-UNRESOLVED | 1 | `pich` |
| SUSPECT | 1 | `saarinen` |
| **Total** | **11** | — |

**Bottom line.** No bibliography item is a wholesale fabrication: 7 resolve exactly, 1 concerns a
real researcher but a document that could not be found, 1 is almost certainly fabricated, and
2 are real sources described incorrectly. The most damaging mis-attribution is the A2 simulation:
the cited Lemma 10 gives `O(N · poly(t(N)))` on a machine with an extra read-only input tape, not
`N · t` on Paper 1's single-tape `OTM`. Hennie crossing sequences originate in **1965**, not 1967.

### Per-item verdict table

| Key | Canonical ID / URL | Verdict | Confidence | Key discrepancy | Correction |
|---|---|---|---|---|---|
| `clay` | https://www.claymath.org/millennium/p-vs-np/ | REAL-RESOLVED | high | none | — |
| `cook2000` | Clay `MPPc.pdf` pp. 87–104; official description https://claymath.org/wp-content/uploads/2022/06/pvsnp.pdf | REAL-RESOLVED | high | key says 2000, entry 2006 | optional key rename |
| `os18` | doi 10.1109/FOCS.2018.00016; ECCC TR18-139 | REAL-RESOLVED | high | none | — |
| `mmw19` | doi 10.1145/3313276.3316396 | REAL-RESOLVED | high | none | — |
| `onetape22` | doi 10.1007/s00224-022-10113-9; DBLP `journals/mst/CheraghchiHMY24`; ECCC TR20-103; LIPIcs 10.4230/LIPIcs.STACS.2021.23 | **MIS-ATTRIBUTED** | high | `N·t` vs `O(N·poly(t))`; extra read-only input tape | §4.1 |
| `ops21` | doi 10.4086/toc.2021.v017a011; https://theoryofcomputing.org/articles/v017a011 | REAL-RESOLVED | high | none | — |
| `pich` | author page https://users.ox.ac.uk/~coml0742; statements RS.pdf/RS2023.pdf/RS2024.pdf | REAL-UNRESOLVED | medium-high | no findable "Feasible complexity theory" 2026 statement | §4.2 |
| `choprs` | doi 10.1145/3538391; LIPIcs 10.4230/LIPIcs.ITCS.2020.70 | REAL-RESOLVED | high | none | — |
| `knuth4a` | TAOCP Vol. 4A §7.1.2; Msoeken–Wille ISMVL 2017 Table I (doi 10.1109/ISMVL.2017.44) reproduces Knuth's row | REAL-RESOLVED | high | manuscript attributes `24640/3088` to Knuth; his row is `25008/2720` | §4.3 |
| `saarinen` | none found | **SUSPECT** | high (for "not findable") | no 2006 work with that title/author found | §4.4 — delete |
| `seidler23` | https://sites.math.rutgers.edu/~bas312/Research/slp/SLP.pdf (Table 4); thesis https://sites.math.rutgers.edu/~zeilberg/Theses/BlairSeidlerThesis.pdf | **MIS-ATTRIBUTED** | high | "J. Seidler / Exact circuit sizes… / 2023 / 25008-2720" vs real "B. A. Seidler / Minimal Circuits… / 2022 / 24784-2944" | §4.5 |

## 2. Resolution detail

### `clay` — REAL-RESOLVED (high)
URL resolves to the Clay Mathematics Institute's official P vs NP page; "Unsolved" badge and Cook's
official problem description link are present. No DOI needed; web page citation is legitimate.

### `cook2000` — REAL-RESOLVED (high)
Book: *The Millennium Prize Problems*, eds. Carlson–Jaffe–Wiles, AMS, 2006. TOC of the Clay copy
(`https://claymath.org/library/monographs/MPPc.pdf`) lists "The P versus NP Problem — Stephen Cook
87"; the following essay begins at 107, and independent bibliographies give 87–104. Cook's own page
(https://cs.toronto.edu/~sacook) hosts the 2000 manuscript; the Clay-hosted official PDF is at
`https://claymath.org/wp-content/uploads/2022/06/pvsnp.pdf`. **No arXiv ID**: arXiv:1001.3816 is a
*plagiarized copy* of Cook's text, not a canonical Cook source — do not cite it. Cosmetic: key
`cook2000` vs published year 2006; acceptable because the essay dates to April 2000.

### `os18` — REAL-RESOLVED (high)
Igor C. Oliveira and Rahul Santhanam, "Hardness Magnification for Natural Problems", FOCS 2018,
pp. 65–76, doi 10.1109/FOCS.2018.00016 (PDF at https://ieee-focs.org/FOCS-2018-Papers/pdfs/59f065.pdf);
preprint ECCC TR18-139. Exact author/title/venue/year/pages match.

### `mmw19` — REAL-RESOLVED (high)
Dylan M. McKay, Cody D. Murray, R. Ryan Williams, STOC '19, pp. 1215–1225,
doi 10.1145/3313276.3316396; author copy https://people.csail.mit.edu/rrw/MCSP-MKTP-stoc19.pdf.
Thms 1.2 and 1.3 exist with the numbers used in the manuscript. Exact match.

### `onetape22` — source REAL-RESOLVED, attribution **MIS-ATTRIBUTED** (high)
The source is thoroughly real: doi 10.1007/s00224-022-10113-9 (published online 27 Dec 2022;
ToCS 68:868–899, 2024), DBLP `journals/mst/CheraghchiHMY24`, ECCC TR20-103, STACS 2021 LIPIcs
10.4230/LIPIcs.STACS.2021.23. Author/title/venue/volume/pages in the bibitem are exact. But two
attributions are wrong:

- *Lemma 10*: the paper says "Any one-pass streaming algorithm with t(N) update time, on inputs of
  length N, can be simulated by a one-tape Turing machine **with a one-way read-only input tape**
  running in time **O(N · poly(t(N)))**" (proof: `N · (poly(t(N)))² = N · poly(t(N))`). The
  manuscript's "state the bound as N·updateTime" is false. Journal appendix A Thm 59 writes
  `N · p(s(N))` only after folding the polynomial overhead into `p` — an informal rename, not a
  stated convention of Lemma 10.
- *Model*: the paper's `DTIME₁` machines have a one-way read-only input tape **and** a two-way
  read/write work tape. Paper 1's `OTM` has one tape (`Nat → Bool`) with the whole truth table
  loaded. The cited simulation therefore proves an upper bound for a stronger model than the
  formalized A2 target.

Verdict MIS-ATTRIBUTED (real source, wrong claim). Correction in §4.1.

### `ops21` — REAL-RESOLVED (high)
Igor C. Oliveira, Ján Pich, Rahul Santhanam, Theory of Computing 17(11), 2021, pp. 1–38,
doi 10.4086/toc.2021.v017a011 (bibtex verified at theoryofcomputing.org/articles/v017a011/bibtex.txt);
preliminary CCC 2019 pp. 27:1–27:29. Exact match.

### `pich` — REAL-UNRESOLVED (medium-high)
Ján Pich is real and his research clearly covers feasible complexity / proof complexity of circuit
lower bounds (https://users.ox.ac.uk/~coml0742; RS.pdf Oct 2021, RS2023.pdf, RS2024.pdf; PhD thesis
*Complexity Theory in Feasible Mathematics*, Charles University 2014; a course "Bounded Arithmetic
and Feasible Complexity Theory"). However, repeated web searches found **no 2026 document titled
"Feasible complexity theory"** by him. The bibitem's justification "cited in the repository's route
file" points to `P=NP.txt` line 100, which itself only asserts "Pich's 2026 research statement on
feasible complexity theory and hardness magnification" — an internal, unverified claim. Because a
real, closely-related document exists (his 2024 research statement), classify REAL-UNRESOLVED
rather than fabricated. Correction in §4.2.

### `choprs` — REAL-RESOLVED (high)
Lijie Chen, Shuichi Hirahara, Igor C. Oliveira, Ján Pich, Ninad Rajgopal, Rahul Santhanam,
"Beyond Natural Proofs: Hardness Magnification and Locality", ITCS 2020 (LIPIcs 70) and J. ACM
69(4), Article 25, 49 pages, Aug 2022, doi 10.1145/3538391. Exact match; Theorem 2(B4O) contains
the fan-in/SIZE₃/adaptivity statement used in the manuscript.

### `knuth4a` — REAL-RESOLVED (high), table attribution off
The book and section are real. Knuth's 4-input combinational-complexity distribution is attested
independently: Table I ("COMBINATIONAL COMPLEXITY OF ALL 4-INPUT FUNCTIONS USING 2-INPUT OPERATORS
[1]", [1] = D. E. Knuth, TAOCP) of Msoeken–Wille, ISMVL 2017, doi 10.1109/ISMVL.2017.44 gives
`10 60 456 2474 10624 24184 25008 2720`; a 1996 Keldysh preprint gives the same row. The
manuscript's bibitem says the book is the "source of the n=3 validation row", but Seidler Table 4
is the actual verified source for `8 30 114 80 24`, and the manuscript's `24640/3088` n=4 row is
not Knuth's. Source exists; claim needs narrowing (§4.3).

### `saarinen` — **SUSPECT** (high confidence in "not findable")
"M. Saarinen, 'Circuit complexity of Boolean functions with four inputs,' 2006" produced no hit
across exact-title, author+topic, DBLP-style and scholar-style web searches. The Saarinens that do
appear work on cryptography (4×4 S-boxes, GCM/GHASH) or unrelated areas. No venue, pages, DOI or
URL is supplied in the bibitem — a placeholder-shaped entry. Verdict SUSPECT (possible fabrication).
Correction: delete (§4.4).

### `seidler23` — **MIS-ATTRIBUTED** (high)
A real author and paper sit behind this entry, but the description is wrong in four fields:
initial (`J.` vs **B. A.**), title ("Exact circuit sizes for four-input Boolean functions" vs
**Minimal Circuits for Boolean Functions of Few Variables**), year (2023 = thesis year; preprint is
**2022**), and table numbers (Table 4 gives n=4 `…24784 2944`, not `…25008 2720`). The `25008/
2720` row is Knuth's combinational complexity. Correction in §4.5.

## 3. Classic-results attributions

| Classic result | Manuscript status | Who proved it / correct citation | Verdict |
|---|---|---|---|
| One-tape simulation of streaming algorithms | Attributed to `onetape22` Lemma 10 + A. Thm 59 as `N·updateTime` | Lemma 10 is Cheraghchi–Hirahara–Myrisiotis–Yoshida (STACS 2021 / ToCS 2022/24) and gives `O(N·poly(t(N)))` on a machine with an extra one-way read-only input tape; Thm 59 is their restatement of a corollary of McKay–Murray–Williams Thm 1.3 | **MIS-ATTRIBUTED** — fix §4.1 |
| Hennie crossing sequences | Not cited in the IEEE tex; Paper 2's M2 milestone will use them | F. C. Hennie, "One-Tape, Off-Line Turing Machine Computations", *Information and Control* 8(6):553–578, **1965**, doi 10.1016/S0019-9958(65)90399-2, DBLP `journals/iandc/Hennie65.html` | **1965, not 1967** — Paper 2 must use 1965 |
| P vs NP formulation | `clay` + `cook2000` | Cook (STOC 1971, "The Complexity of Theorem Proving Procedures") and independently Levin (1971/73); Clay page states 1971; Cook's Clay essay is the cited 2006 item | CONFIRMED as cited |
| NP-complete reductions / Karp | Not cited in the tex | Karp (STOC 1972, "Reducibility Among Combinatorial Problems") — no manuscript claim to check | N/A (no error) |
| Arora–Barak-style textbook attribution | Not cited in the tex | no claim to check | N/A (no error) |
| Natural proofs barrier | `choprs` discusses it; no direct Razborov–Rudich citation in tex | Razborov–Rudich, STOC 1994, pp. 204–213 (cited inside `choprs`) | CONFIRMED indirectly |
| Locality barrier | `choprs` | Chen–Hirahara–Oliveira–Pich–Rajgopal–Santhanam, ITCS 2020 / JACM 2022, Thm 2(B4O) | CONFIRMED |

## 4. Suggested corrections

### 4.1 `onetape22` A2 sentence (manuscript §2 and §5)
Replace the "which state the bound as N·updateTime; simulation overhead is absorbed into the update
time by that convention" clause with:
> \cite{onetape22} Lemma 10 states an $O(N\cdot\mathrm{poly}(t(N)))$ simulation on a machine with
> an additional one-way read-only input tape; appendix A, Thm 59 applies it with $t = p(s(n))$ and
> writes $N\cdot p(s(n))$, folding the polynomial overhead into $p$. Paper 1's A2 uses the
> contracted $N\cdot\mathit{updateTime}$ form on a single-tape \texttt{OTM}; realizing it on that
> model is an explicit obligation.

### 4.2 `pich`
> \bibitem{pich} J. Pich, \emph{Research statement}, 2024. [Online]. Available:
> \url{https://users.ox.ac.uk/~coml0742/RS2024.pdf}.

Drop "2026" and "Feasible complexity theory" as a document title; keep the research-interest
attribution only. Attribute magnification proper to `os18`, `mmw19`, `ops21`.

### 4.3 `knuth4a`
Keep the book, but narrow the claim: it supports the published 4-input DAG/combinational row
`10/60/456/2474/10624/24184/25008/2720` (see also doi 10.1109/ISMVL.2017.44, Table I). Do not
attribute `24640/3088` to it; that row is the repository's tree-formula enumeration.

### 4.4 `saarinen`
Delete the `\bibitem{saarinen}` entry and all `\cite{saarinen}` uses. If a citation for the n=3 row
is needed, use `\cite{seidler23}` (Table 4, verified `8 30 114 80 24`).

### 4.5 `seidler23`
> \bibitem{seidler23} B. A. Seidler, ``Minimal Circuits for Boolean Functions of Few Variables,''
> 2022, Table 4. [Online]. Available:
> \url{https://sites.math.rutgers.edu/~bas312/Research/slp/SLP.pdf}. Table 4: n=3
> $8/30/114/80/24$; n=4 $10/60/456/2474/10624/24184/24784/2944$.

## 5. Reference-list hygiene scan

| Check | Finding |
|---|---|
| Duplicate keys or duplicate entries | none — 11 distinct keys, 11 distinct works |
| Placeholder / empty fields | `\bibitem{saarinen}` has only author, title, year, and a parenthetical role — no venue, pages, DOI or URL (placeholder-shaped, and unverifiable); `\bibitem{pich}` cites an internal route file instead of a publication |
| Malformed BibTeX fields | none syntactically; all `\bibitem`s have matching `\cite` keys; `\xurl` + `\url{}` used consistently |
| Key/year mismatch | `cook2000` key vs 2006 publication year (essay dated 2000 — acceptable, but confusing) |
| Mixed version info | `onetape22` and `choprs` cite both conference and journal versions — legitimate; `onetape22` explicitly says the lemma/theorem numbers are the journal version's (verified true) |
| Number attribution errors | `seidler23` (24784/2944 → wrongly 25008/2720), `knuth4a` (25008/2720 → wrongly 24640/3088 in the text), `saarinen` (no source) |
| AGPL/watermark | present in tex (lines 1–2, 11–27) — no citation-related issue |

---

Copyright (C) 2026 Adi (Noor Tauqir) — AGPLv3
