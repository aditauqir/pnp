# SVM phase-guess experiment

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under the GNU Affero General Public License, version 3.

## Question

Can a learned phase guess find a satisfying assignment before the exact search does?

The guess is only a shortcut. The program checks it and then checks all assignments in order if the guess fails. A wrong guess cannot change the SAT answer.

## Setup

- Code: `svm_phase.rs`, standalone Rust, no external crates.
- Seed: fixed, so the run can be repeated.
- Variables per formula: 12.
- Clauses per formula: 48, with 3 distinct variables per clause.
- Training set: 400 generated formulas, or 4,800 variable labels.
- Test sets: 100 formulas per set.
- Every generated clause is made true by the hidden planted assignment.

For training and the first test set, each literal is chosen to agree with the planted assignment with probability 0.75. If all three literals in a clause would be false, one literal is changed to true. The shifted test uses probability 0.50 and the same final clause check. Every formula in both sets is still satisfiable.

## Features and model

For each variable, the program uses four features. If there are `m` clauses:

- Positive occurrence count divided by `m`.
- Negative occurrence count divided by `m`.
- Positive Jeroslow-Wang score divided by `m`.
- Negative Jeroslow-Wang score divided by `m`.

The score for a literal occurrence in a clause of length `k` is `2^-k`. The four numbers are input to a linear hinge-loss classifier. Training uses 180 shuffled passes with a decreasing step size and a fixed regularization value. The count baseline chooses the phase with more occurrences; a tie means true.

The training target is the planted value of each variable. The score is a weighted sum of the four features plus a bias. The predicted value is true when that score is at least zero. Training applies a hinge-loss update when a sample's signed score is below one, and shrinks the weights on each step. The model is trained once; it is not updated while a formula is being searched.

The generator uses a fixed 64-bit linear-congruential random sequence with seed `0x504e_505f_5341_54`. It shuffles sample order during each training pass. The same program and compiler settings should produce the same counts.

## Results

The program reports phase accuracy against the planted labels, how often a full guess satisfies the formula, and how many complete assignments are checked. Assignment counts include the initial guess and skip that same assignment during fallback if it appears again.

Plain enumeration visits assignments in increasing bit-mask order, with variable 1 as the low bit. The occurrence-count method also tries its guess first, then uses the same fallback. It is a useful control because the SVM features include literal occurrence counts.

The count in the table is an integer mean over 100 formulas. The formulas have many possible satisfying assignments, so matching the planted labels is a different target from satisfying the clauses. The `Satisfying guesses` column measures the latter directly.

| Test set | Guess | Phase accuracy | Satisfying guesses | Average assignments checked |
| --- | --- | ---: | ---: | ---: |
| Same distribution | SVM | 90.6% | 74 / 100 | 85 |
| Same distribution | Occurrence count | 95.1% | 88 / 100 | 57 |
| Same distribution | Plain enumeration | — | — | 247 |
| Shifted distribution | SVM | 58.6% | 3 / 100 | 1121 |
| Shifted distribution | Occurrence count | 59.8% | 4 / 100 | 1092 |
| Shifted distribution | Plain enumeration | — | — | 1138 |

The SVM has lower phase accuracy and fewer satisfying guesses than the count rule here. In the shifted set, both guesses are weak. Phase accuracy alone does not say whether the full assignment satisfies every clause.

## Exact fallback check

The program also tries a formula with the unit clauses `(x1)` and `(not x1)`. With 12 variables, the contradiction remains no matter how the other variables are set. The run checks all 4,096 assignments. An assertion checks this count.

The Lean file `svm_phase.lean` proves the general wrapper statement: trying any candidate first and then running exhaustive search returns true exactly when some assignment satisfies the predicate. It does not prove that this Rust trainer matches Lean's definition or that the fallback is fast.

The wrapper theorem does not depend on how the candidate was produced. A neural model, an SVM, an occurrence score, or a random guess can use the same wrapper. Soundness comes from checking the candidate. Completeness comes from exhaustive fallback. The worst case remains exponential because the fallback may inspect all `2^n` assignments.

## Limit

The formulas are synthetic, small, and generated from a planted solution. The labels are known because the generator made them. The model was trained on only one distribution. These results do not show behavior on arbitrary SAT inputs, and they do not prove any polynomial worst-case bound. In this run, the simple count rule worked better than the SVM.

## Source papers

- Huang, Li, and Li, [SVM-based prediction for SAT](https://doi.org/10.1049/cje.2019.01.004). Their complete method uses predicted phases and order within DPLL search.
- Selsam et al., [NeuroSAT](https://arxiv.org/abs/1802.03685).
- Selsam and Bjørner, [Neural guidance for complete SAT solvers](https://arxiv.org/abs/1903.04671).

Huang et al. use an SVM to predict phases and variable order inside a complete DPLL solver. Their feature set includes positive and negative occurrence counts and short-clause scores. Their results compare finite SATLIB and DIMACS instances. This experiment borrows that phase-guess idea and uses the same kind of short-clause score.

NeuroCore takes a different path: it predicts variables likely to occur in an unsatisfiable core and periodically changes scores inside existing CDCL solvers. The authors report more instances solved within fixed time limits on SATCOMP 2018. These numbers are benchmark results for those solvers and datasets. They are not a bound over all SAT inputs.

Both papers keep a complete search procedure. This experiment also keeps a complete fallback, but its fallback is plain enumeration. Replacing the score source does not change the proof burden: the full exact solver still needs a polynomial bound for every input.

## Cost accounting

Assignment checks count candidate formula evaluations only.
They do not count feature extraction, model training, prediction, or file parsing.
The SVM trains once on 400 formulas before the test sets run.
Occurrence counts need no training and are cheaper to compute.
These numbers measure search work, not end-to-end runtime.
A runtime comparison needs timed full runs on named hardware.
Training cost matters when there are few formulas to solve.

Run from the repository root with `rustc --edition=2024 final_solution/open_3sat/svm_phase.rs -o probes/legacy/svm_phase && probes/legacy/svm_phase`.
