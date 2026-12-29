# Walk moments and the degree–diameter problem

Wentao Li and ChatGPT (OpenAI) · December 26, 2026

[Paper](paper.pdf) · [Source](paper.tex) · [Directed argument](directed.tex) · [Checks](checks.txt) · [Problem statement](target.json)

## Reading guide

The input is a degree bound d and a diameter bound k. The directed version bounds outdegree. We follow the “at most” convention of [Pineda-Villavicencio and Wood, Section 1](https://arxiv.org/abs/1307.4456v3) and use [the December 24 ProofAtlas list](https://www.proofatlas.ai/open-problems/#problem-degree-diameter-problem-for-graphs) for the question.

- Theorem 1 gives an exact finite expression for the order and an extremal graph. In Section 2, each row has d places to write neighbor labels. Each route adds three moments at every place it uses. Equality in the variance identity makes those labels consistent across all routes. The highest exponent of the output polynomial gives both the order and all lists.
- Theorem 2 bounds the time to list **all** labelled extremizers as d grows for each fixed k. In Section 3, the test in (5) reconstructs a near-Moore graph after sampling a small fraction of its edges. Section 4 deals with asymmetric distances by coding either rows or columns.

The exact expression is computationally expensive. Finite search was already possible from the Moore bound. The quantitative contribution is the reconstruction and listing bound. No classification of the extremal families, new table entry or change of ProofAtlas status is claimed.

## Reproduce the checks

Use Python 3.10 or later and the standard library. Run the following commands inside the paper directory.

    python3 -B routes.py --check
    python3 -B formula.py
    python3 -B routes.py 2 2 --directed
    python3 -B routes.py 3 2

The last two commands return the order and a list of edges labelled from 1. The checks compare the feasible sets against direct enumeration. The degree checks verify the lists decoded from the highest exponent. The two small integer checks use the formula in Section 2 with a power-of-two base large enough to prevent carries.

Use the following command to retain all moment triples with their multiplicities at one order.

    python3 -B routes.py 1 2 --order 3 --literal --directed

The default computation merges terms with the same neighbor sets. Its witness can differ from the one with the highest code. Both versions can run out of time or memory even on small inputs. Neither implements the asymptotic compression algorithms.

## Build

    sha256sum -c SHA256SUMS
    sh build.sh

The build script runs pdfLaTeX twice. The PDF links to its sources in the bibliography.
