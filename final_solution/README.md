# Current deliverables

Prepared by Adi (Noor Tauqir). Licensed under AGPL-3.0.

This folder contains an exact SAT baseline and a short account of its limits.
It does not contain a proof of P = NP.

- `statement.md` is the plain-language statement. Its first paragraph has 50 words.
- `IEEE_paper.tex` is the IEEE conference-style source.
- `IEEE_paper.pdf` is the compiled paper, with the author watermark on each page.
- `solution.py` reads DIMACS CNF and searches assignments exactly.
- `proof.lean` proves correctness of finite exhaustive search for any Boolean
  predicate on fixed-width assignments.
- `solved_3sat/` records the SAT question, complexity, and proof boundary.
- `this_prompt.txt` is a byte-for-byte copy of the original prompt.

The Python program may take exponential time. The Lean theorem does not state
or prove a polynomial runtime. See `solved_3sat/README.md` before treating this
checkpoint as a P=NP result.
