# Adjacency spectrum attempt

I tried using the exact characteristic polynomial of the adjacency matrix as a compact graph signature. It is computable in polynomial bit time: matrix powers through `A^n` take O(n⁴) integer operations, and each entry has O(n log n) bits. Newton's identities recover the characteristic polynomial from those traces.

This signature loses information needed by Hamiltonian Path. The Rust probe finds two six-vertex graphs with the same exact polynomial, `x⁶ - 7x⁴ - 4x³ + 7x² + 4x - 1`. One has no Hamilton path. The other has path `4-1-3-2-0-5`. Lean checks equal power traces, checks the no-path result by subset recurrence, and checks the positive witness.

So adjacency eigenvalues alone cannot decide the problem. A richer algebraic object might retain enough labels, but the simple polynomial-size spectrum route fails on this pair.
