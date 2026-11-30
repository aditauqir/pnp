# Nilpotent conflict marker collapses

The inclusion–exclusion idea keeps `a²=a` and `b²=b` for repeated force events, with `ab` marking a conflict. If the conflict marker is `e=ab`, commutativity gives `(ab)²=a²b²=ab`, so `e²=e`. Requiring `e²=0` then forces `e=0`. Lean checks this with no added axioms in [`ie_nilpotent_collapse.lean`](ie_nilpotent_collapse.lean).

So the proposed nilpotent marker adds no nonzero conflict state while the original idempotent force rules remain. A different algebra could still be tried, but it needs a proved weight evaluation. This check does not evaluate the inclusion–exclusion circuit or solve SAT.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
