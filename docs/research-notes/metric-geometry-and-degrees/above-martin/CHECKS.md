# Scope and verification notes

## Original question

[Lutz and Siskind, §7, Question 6](https://arxiv.org/pdf/2305.19646v3#page=43) asks for an ultrafilter on the Turing degrees strictly above Martin measure. Their [Definitions 5.11–5.12](https://arxiv.org/pdf/2305.19646v3#page=31) make the reverse reduction part of the question. Distinctness alone does not suffice. Theorem A produces an ultrafilter on the specified set and proves the pointwise projection and failure of every reverse reduction. This is a separate question from the full Martin conjecture.

## Checks on the construction

1. At each finite stage the search for an extension with convergent computation is a halting question for an ordinary machine. The parameters at that stage are finite, even if earlier stages used the halting oracle. Failure to find either type of witness would imply a computable algorithm for the halting problem.
2. All possible finite assignments to the earlier coding columns on the initial rows are handled before placing the next column. The oracle diagonalization therefore works simultaneously for all choices of the degree and of the reals in its lower cone. Prescribing finitely many bits on a fresh row is always possible, since eventually zero sequences are allowed.
3. The topology used for category gives the coded part of a row the discrete topology. This is essential. Requiring a fixed representative of the degree to occur somewhere among the rows is open dense. A finite permutation can move the rows of any given condition to fresh rows, and it is a computable permutation of the array without access to the coding set.
4. The ultrafilter limit uses only the collection of all reals in each lower cone. No global choice of representatives is used. A representative is fixed locally only to show the occurrence of one row is dense.
5. For strictness the measure theorem applies to a local lift extended to the Turing saturation, which is Borel and conull. The final game uses no lift. The bit of the first player and a finite history may be hardwired when computing the real that cannot be followed. This deals with all histories and allows the search in each round to terminate.

## Sources and scope of priority

[Conley, Jackson, Marks, Seward and Tucker-Drob, Theorem 1.8 and §3.4](https://arxiv.org/abs/1611.02204) obtain a reduction to an ultrafilter on the quotient by eventual equality. Combined with the Glimm–Effros dichotomy, this supplies the forward reduction to an ultrafilter on degrees. One can also restrict to degrees avoiding the halting problem by applying the dichotomy on that invariant comeager set, where Turing equivalence is nonsmooth by category ergodicity and countability of classes. Combined with the companion rigidity result, this gives another route to strictness. The new direct construction has the additional feature that the projection is simply adjoining the halting problem. The two answers on ultrafilters share a key argument and should be considered together when assessing impact.

The strictness proof uses [Crone and coauthors, Theorem 5.7](https://arxiv.org/pdf/1910.11181v1#page=16), the [Kjos-Hanssen measure theorem](https://github.com/bjoernkjoshanssen/martin/tree/1d5f4e90c817d68f1bb496a51b6c5e58f2acfbcd/palomar/random-slice), and [Liu, Theorem 1.2 and §§2–3](https://arxiv.org/abs/2612.38576v2). It is the special case of the companion paper on Rudin–Keisler rigidity needed for the explicit projection.

Searches through December 26, 2026 UTC covered arXiv, DataCite, GitHub repository descriptions and READMEs, and Hexagon using combinations of Martin measure, Turing degrees, Rudin–Keisler, strong ergodicity and ultrafilters. The earlier reduction cited above is important. No explicit earlier resolution of the strict question or construction with these projection properties was found in the sources searched. This cannot exclude simultaneous work or unindexed sources.

## Reproducible tests

The finite script checks 65,536 compatible assignments of witness bits against prescribed early and future columns and checks moving finite sets of constrained rows away from each other. It cannot test the halting oracle, determinacy, the category argument or strictness.
