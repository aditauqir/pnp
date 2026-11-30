<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Does the Hamiltonian-cycle circuit bound imply `P ≠ NP`?

**Status: OPEN.** The lower bound is not a proof of `P ≠ NP`. The tempting chain has two gaps:

```text
P = NP  ⇒  count Hamiltonian cycles in polynomial time
        ⇒  small arithmetic circuit for the Hamiltonian-cycle polynomial
        ⇒  contradict the circuit lower bound
```

## Decision is not counting

`P = NP` would put the YES/NO question “does this graph have a Hamiltonian cycle?” in P. It does not by itself give the number of Hamiltonian cycles. Counting is a `#P` task: a graph may have up to `(n−1)!` tours, and a verifier for one tour only confirms one witness. A direct query asking for `k` distinct tours can require a list of `k` tours, which is not a polynomial-size certificate when `k` is large. Self-reduction from an existence oracle can still visit exponentially many prefixes.

Thus the first arrow is not established by `P = NP`; it adds a counting assumption such as `#HC ∈ FP`. This note does not claim that the implication is false as a mathematical statement.

## Counting on graphs is not a formal polynomial circuit

Even if an algorithm counted tours in polynomial time on ordinary graphs, it would only compute the count on `0/1` adjacency matrices. That gives Boolean circuits for those inputs. Turning those into arithmetic circuits that compute the formal Hamiltonian-cycle polynomial is a separate step.

Agreement on Boolean inputs does not force formal polynomial equality: `x²` and `x` agree for `x ∈ {0,1}`, but are different polynomials. An arithmetic circuit obtained by translating a Boolean circuit may have higher-degree terms. The theorem concerns the formal polynomial, or its degree-`N` component; it does not bound every polynomial that happens to give the same values on graph inputs.

## What the preprint and Lean scope say

The paper claims a superpolynomial lower bound for arithmetic circuits approximating the degree-`N` component of the directed Hamiltonian-cycle polynomial, and an analogous result for the permanent outside characteristic two. [Primary paper](https://github.com/openai/math/blob/main/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/paper.pdf)

The formalization scope page says Lean proves an eventual superpolynomial lower bound for **exact** arithmetic circuits computing the Hamiltonian-cycle polynomial. It also says the paper’s stronger degree-component border-circuit bound remains unformalized. The Lean theorem file states the exact circuit-size corollary. [Formalization scope](https://github.com/openai/math/blob/main/lean/docs/379.md) · [Lean theorem](https://github.com/openai/math/blob/main/lean/OAI/Computability/VPVNP/Separation.lean)

Neither circuit lower bound is a lower bound for Boolean decision circuits for Hamiltonian Path or TSP. `P = NP` would not contradict the formalized exact arithmetic-circuit theorem through the two unsupported arrows above.

The paper places the Hamiltonian-cycle polynomial in algebraic `VNP`, a class of polynomial families formed by summing arithmetic verifiers over Boolean witnesses. Separating algebraic `VP` from `VNP` is not itself a separation of Boolean `P` from `NP`.

## What would be needed for that contradiction

One would need a proved route from `P = NP` to a polynomial-time **counting** algorithm, then a polynomial-overhead conversion from that algorithm to an arithmetic circuit computing the formal polynomial in the theorem’s model. The preprint and its formalization scope do not provide either route. Therefore they do not establish `P ≠ NP`.
