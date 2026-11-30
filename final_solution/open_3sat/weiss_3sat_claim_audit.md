# Weiss 3-SAT claim audit

**Status: OPEN.** This audit finds a gap in the polynomial-time proof. It does not refute the proposed decision method or prove its conclusion false.

## Paper and claim

I checked Angela Weiss, [*A Polynomial Decision for 3-SAT*, arXiv:2208.12598v3](https://arxiv.org/pdf/2208.12598v3), dated 7 June 2024. The abstract claims a polynomial-time and polynomial-space decision procedure for 3-SAT. If correct, it would imply `P = NP` because 3-SAT is NP-complete.

The paper first changes a 3-CNF formula into a “pivoted” formula (§4). It builds labeled cylindrical and closed digraphs for that formula (§2). The decision is reduced to whether a compatible antichain exists in the closed digraph. It then linearizes the digraph by lifting vertices, multiplying branches, and adding labels (§3.1), and constructs nested digraphs to search for compatible antichains (§3.2). The stated result is Theorem 3.29: the pivoted formula is unsatisfiable exactly when the final nested-antichain iteration is empty.

## Runtime proof gap

Section 5 claims polynomial bounds in the number `|V|` of literals. It bounds the initial cylindrical digraph by `|V|` vertices and at most `|V|²` edges, then bounds the family of closed digraphs by at most `|V|` graphs, each with at most `|V|²` vertices and `|V|³` edges (Lemma 5.4, pp. 29–30).

The next step is not established. Proposition 5.6 (p. 31) calls lifting, branch multiplication, and label addition linearly bounded. Its proof notes only that one multiplication factor is no more than the maximum branch count, bounded by `|V|³`. It gives no recurrence or amortized argument for the size after multiple multiplications. A polynomial-size operation repeated a polynomial number of times can still produce a super-polynomial or exponential output when each operation copies prior structure.

The following size analysis assumes the missing bound. It says the number of multiplications is at most `|V|²` and proceeds with `|V|²` columns and `|V|²` edges. Lemma 5.7 (pp. 31–32) and Proposition 5.8 (p. 32) then count the nested-digraph work under those assumed dimensions. The paper does not derive that the linearized graph or intermediate nested digraphs stay within them after repeated copying and union. This leaves the claimed polynomial runtime unproved in the checked version.

This is a gap in the proof of the bound, not a proof that the algorithm actually takes exponential time. A chain of split-and-merge (“diamond”) layers is a natural stress case: it has only linear-size input but exponentially many source-to-sink paths. The paper’s operations may be intended to compress the relevant path information, so path count alone does not refute them. A rigorous runtime proof needs to show that the specified copying and label rules preserve the needed information while keeping the represented structures polynomially bounded.

## Correctness and implementation limits

Theorem 3.29 relies on the claim that linearization preserves existence of compatible antichains and on the maximal-nested-subdigraph construction in Pseudocode 3.24. Lemma 3.16 (pp. 19–20) sketches a map from antichains before linearization to ones after it, but its proof does not fully establish that this map preserves compatibility in both directions. Proposition 3.25 (pp. 23–24) asserts that the pseudocode computes the required maximal nested subdigraph; its proof mainly describes the filtering steps rather than proving that all and only valid compatible structures survive.

The paper’s descriptions are not a sufficiently unambiguous executable specification for me to claim a faithful exhaustive test. For example, the linearization procedure permits arbitrary branch ordering and speaks of multiplying branches without a concrete representation invariant; the nested-digraph pseudocode also has inconsistent indices and edge/label notation. No small-instance mismatch was therefore verified. These issues are recorded as proof and specification obligations, not as a counterexample.

## What would close this audit

1. Give an exact deterministic implementation of the pivoted-formula construction, linearization, and nested-digraph search.
2. Prove a polynomial bound on every intermediate object after all branch copies and unions, in terms of the encoded input length.
3. Prove the compatible-antichain equivalences used by Theorem 3.29, including both directions through linearization and nested-digraph filtering.
4. Only after those details are fixed, compare the implementation with exhaustive 3-SAT on small formulas. Such checks would test examples, not replace the proofs.

The requested `P = NP` consequence remains open: the checked paper supplies a proposed route, but the checked text does not establish its polynomial bound or fully justify all correctness transitions.
