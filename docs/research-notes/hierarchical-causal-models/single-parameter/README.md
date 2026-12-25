# Global identification along a single policy parameter in hierarchical causal models

Wentao Li and ChatGPT (OpenAI) · Research draft · December 25, 2026

[Paper](paper.pdf) · [Source](paper.tex) · [BibTeX](citation.bib) · [Exact question](target.json) · [Arithmetic checks](check.py)

The target is the proportion of units in which a binary response has the same probability across groups under a fixed policy. One independent coin bias varies. The graph, outcome policy and event stay fixed. There are countably many groups and possible values for another subunit.

The paper proves a limit on any terminating test for a class that includes this target. It does not give a terminating algorithm for the general identification problem. The supplied-law formula of Proposition 2.1 is complete for the stated graph. The elementary global test for the full group–response law in Corollary 2.2 contrasts with the hardness result for the fixed event.

## Reading guide

- Section 2 determines the exact class of possible intervened distributions at a compatible observation. The positive propensity condition permits a propensity of one at some hidden states. This matters for attaining the endpoints.
- Section 3 encodes a branch by summable deviations of a probability vector. The geometric recurrence prevents a branch from representing the wrong coin bias. All forbidden nodes remain in the alphabet.
- Section 4 implements each equation as a group response probability. The reference group and the single distinguished group separate equality of responses from the latent treatment effect.
- Section 5 uses a single decidable tree for both continuous reductions and dyadic inputs.

[Weinstein and Blei, pp. 10, 16, 26–27 and 36](https://www.jmlr.org/papers/volume27/25-0899/25-0899.pdf) specify the problem and assumptions. [Sun, Sections 3, 5 and 6](https://hexagonmath.org/2612.07836v1) gives a countable identification rule, hardness at a given population, and global coanalytic hardness when the event can vary. This draft fixes the event and changes one scalar. Priority and formal verification are not claimed.

Run the following from this directory.

    sha256sum -c SHA256SUMS
    python3 check.py
    sh build.sh

The checker verifies examples of the mixtures, centering constants, affine group means, geometric recurrences, root interaction and dyadic coding. It cannot test infinite well-foundedness.

[Both papers on hierarchical causal models](../) · [Research notes](../../../../#other-research-notes)
