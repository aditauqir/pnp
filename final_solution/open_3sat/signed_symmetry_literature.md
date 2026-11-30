<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Prior art for SAT symmetry counts

**Status: OPEN. No novelty claim.** The class-count method is close to existing work on SAT symmetry, structural-width algorithms, and orbit representatives.

## Closest results

- **Bounded symmetric clique-width.** Slivovsky and Szeider prove polynomial-time `#SAT` for formula classes whose incidence graphs have bounded symmetric clique-width; their abstract also states results for bounded clique-width and bounded rank-width. This is the closest structural algorithm: it uses a graph-width restriction and counts satisfying assignments. Our code decides satisfiability after finding variable classes by verified swaps and global complements, then eliminates factors over their reduced counts. The relationship between their graph parameter and our count-factor width has not been worked out. [Paper](https://arxiv.org/abs/1409.8464)
- **Symmetry-group analysis.** Anders, Schweitzer, and Soos give algorithms for decomposing SAT symmetry groups, finding equivalent orbits, and finding natural group actions. They describe instance-quasi-linear running time for those interface computations, measured against the formula and returned group description. This directly overlaps orbit discovery and group structure; the paper's abstract does not claim a general SAT decision algorithm or count-factor elimination. [Paper](https://arxiv.org/abs/2306.00613)
- **Symmetry preprocessing.** Anders studies using SAT preprocessing to detect symmetries faster. This concerns symmetry discovery, not a polynomial worst-case SAT solver. [Paper](https://arxiv.org/abs/2205.12799)
- **Orbitopal fixing.** Aloul, Markov, and Sakallah add symmetry-breaking unit clauses to practical proof-producing SAT solvers and provide substitution-redundancy certificates. The abstract reports benchmark speedups on symmetry-rich cases. This is a solver improvement, not an all-input polynomial bound. [Paper](https://arxiv.org/abs/2601.16855)
- **Signed permutations.** Heule's propositional-proof presentation defines solution symmetries using signed variable permutations, which allow variable renaming and polarity flips. Complementing every variable in one verified class is a special case of this known group action. [Presentation](https://www.cs.utexas.edu/~moore/acl2/seminar/2015.11.02-heule/ACL2-15.pdf)

## What this means for this route

The current implementation's `min(c, k-c)` state is the orbit representative for a class whose variables can be permuted and complemented together. That is a direct symmetry quotient; the representative itself is not a novelty claim. The broader even-flip cases in `signed_symmetry_route.md` also come from ordinary group orbits.

The possible contribution to investigate is the exact combination of these verified class actions with clause-orbit factors and bounded-width elimination. No comparison currently proves that this combination falls outside an existing structural-width result. Check that relation on explicit formula families before making any originality claim.

The cited results all use structural restrictions or improve practical symmetry processing. None gives a polynomial algorithm for arbitrary 3-SAT. Formulas with no useful class symmetries can still have a dense, high-width factor graph; this prepass returns `UNSUPPORTED` there and the DPLL fallback can take exponential time.

## Evidence source

Searches and abstract fetches were run through the repository's Pi MCP bridge and the configured local `Ternary-Bonsai-2.5-27B-PTQ1_0.gguf` literature agent. The model summaries are unverified; the statements above were checked against the primary-source abstracts or presentation linked above. This was a focused search, not an exhaustive novelty review.
