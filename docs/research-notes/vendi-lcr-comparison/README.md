# Comparing Vendi and Leinster–Cobbold diversity at every order

Wentao Li · November 2026 · Prepared with assistance from OpenAI GPT-6.2 Astra

**The Vendi score is at least the Leinster–Cobbold–Reeve diversity at every order**, including negative orders for singular similarity matrices. Here the matrix is positive semidefinite, its entries lie in $[0,1]$, and its diagonal is one. The score uses the positive eigenvalues, as in the original authors’ code. The comparison extends to arbitrary item frequencies.

[Proof (PDF)](vendi-lcr-comparison.pdf) · [LaTeX](vendi-lcr-comparison.tex) · [Rational checks](verify.py)

In 2025 Phuc Nguyen, Josiah Couch, Rahul Bansal, Alexandra Morgan, Chris Tam, Miao Li, Rima Arnaout and Ramy Arnaout proposed the all-orders inequality for uniform item frequencies. Their 2026 paper proved it for nonnegative orders and for negative orders at full rank. Kang subsequently proved the singular case at negative orders. Perturbing a singular matrix to full rank can introduce tiny positive eigenvalues that dominate a negative-order score. [Original Conjecture 1 and Appendix A.1](https://arxiv.org/abs/2511.03849v1) · [Published Theorem 1](https://doi.org/10.1103/n2s3-2g85)

Each item determines a probability distribution on the positive eigenvalues. Its mean is at most that item’s average similarity. Jensen’s inequality compares the two diversities. At each finite order the scores agree precisely when the items separate into classes with similarity one inside each class and zero between classes. [Vendi scores in machine learning](https://proceedings.mlr.press/v238/pasarkar24a.html)

**Priority.** Myeongjin Kang gave the singular negative-order proof in October 2026, using spectral Jensen and the authors’ positive-support convention. Together with Nguyen and colleagues’ published theorem, this already settles the uniform conjecture. The weighted formulation also follows by duplicating items for rational weights and passing to a limit with fixed support and rank. This note records a unified proof and its equality condition. It is outside the solved catalogue. [Kang’s preprint](https://mathdb.com/abs/2610.00769) · [Supporting archive](https://doi.org/10.5281/zenodo.23718201)
