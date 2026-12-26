# Four questions in metric geometry and functional analysis

Wentao Li and ChatGPT (OpenAI) · December 26, 2026 UTC

Three manuscripts present proposed complete arguments for four questions. The sources below are the original research articles and monograph.

| Source | Conclusion | Paper and notes |
|---|---|---|
| [Chang, Naor and Ren, Question 74](https://arxiv.org/pdf/2410.21931v3#page=72) | Sharp order of scalar average distortion for all dimensions and moment orders, including logarithmic growth for quadratic distortion in the supremum norm. | [PDF](average/paper.pdf) · [Notes](average/CHECKS.md) |
| [Naor, Remark 105](https://content.ems.press/assets/public/full-texts/books/283/online-pdf/978-3-98547-569-8.pdf#page=96) | Every central cube section contains a symmetric body whose maximal hyperplane projection divided by volume is at most 5/2. | [PDF](cube/paper.pdf) · [Notes](cube/CHECKS.md) |
| [Naor and Ren, unitary ideal conjecture](https://arxiv.org/pdf/2502.10543v3#page=16) | A Lipschitz Hilbert embedding of the operator ideal ball with inverse Hölder exponent 2/p under the stated power types. | [Theorem A](ideals/paper.pdf) · [Notes](ideals/CHECKS.md) |
| [Naor and Ren, Problem 1.18](https://arxiv.org/pdf/2502.10543v3#page=17) | The requested inclusion for the Schatten Mazur map and sufficient radii for the unconditional basis setting. | [Theorems B and C](ideals/paper.pdf) · [Notes](ideals/CHECKS.md) |

## How to check the files

Run **python3 verify.py** in the extracted directory using Python 3.10+ and pdfLaTeX. It verifies SHA-256 checksums, executes the finite tests and rebuilds each PDF twice in a temporary directory. With a different TeX installation the PDF bytes may differ. Use **python3 verify.py --no-tex** for checksums and the Python tests only. Each paper is self-contained as a LaTeX source file.

The proofs are written mathematical arguments. The tests check examples and identities. There is no Lean formalization in this collection. The source notes identify the most relevant earlier work found. Bibliographic searches included arXiv, citation indexes and Hexagon. Some searches timed out or were rate-limited, and the literature search cannot establish priority.

Wentao Li initiated the investigation. ChatGPT (OpenAI) developed the arguments, manuscripts and checks.
