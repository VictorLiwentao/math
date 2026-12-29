# Two convergent integrals for the cubic lattice connective constant

[Planar case](../square-lattice-integral/) · [Bridge bounds](../lattice-bridges/)

Wentao Li and ChatGPT (OpenAI) · Research draft · December 25, 2026

[Paper](paper.pdf) · [Main source](paper.tex) · [Finite certificates](finite.tex) · [Checks](check.py) · [Verification and prior work](verification.md)

A self-avoiding walk takes unit steps in the cubic lattice and never visits a site twice. The number of such walks grows exponentially. What is the base of that exponential?

**Theorem 1.1** expresses the growth constant using two fixed nested integrals, one with six real variables and one with seven. Neither requires counts of walks or an unknown parameter as input. The two truncations approach the answer from opposite sides. Section 8 gives a second way to enclose the constant by finite rational operations followed by elementary functions.

## How the proof works

- **Page 2** specifies every integrand. The local choices at one site are to leave it unused, pass through it once, or end there.
- **Pages 3–4** use a clock to rule out detached cycles. A single angle enforces agreement between adjacent steps. A jump in the derivative of a periodic weight recovers the lattice from ordinary integrals.
- **Pages 4–6** compare splitting walks and joining bridges. The two inequalities go in opposite directions. A scale integral isolates the common growth rate.
- **Pages 7–8** give a finite enclosure and discuss the cost of evaluation.

## Interpretation

[ProofAtlas entry 499](target.json) asks for the exact value. This draft proves an exact integral representation. All lengths and all configurations enter the proof. The rapidly growing Fourier frequencies encode the original constraints. Whether this type of evaluation satisfies the intended open problem is a separate question. No algebraic simplification, improved decimal estimate, priority claim or claim of acceptance is made.

## Reproduce

Run `sh build.sh` in this folder with pdfLaTeX and Python 3. The script compiles twice, checks the log, runs the finite tests and compares them with [the recorded output](verification.txt). It uses no network access. The checks do not perform numerical quadrature.
