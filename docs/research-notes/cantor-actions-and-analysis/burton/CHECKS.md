# Source and proof checks

## Exact question

- Robert Burton’s question is recorded in Richard C. Bradley, [Basic properties of strong mixing conditions, Question 10, pp. 135–136](https://arxiv.org/pdf/math/0511078#page=29). It asks for a nondegenerate, strictly stationary finite-state field, preferably binary, in every dimension at least two, with lattice half-space 1-dependence and measurability with respect to its own tail modulo null sets.
- [Bradley’s 1994 paper](https://doi.org/10.1090/S0002-9939-1994-1219721-3) gave a real-valued construction. The abstract was checked through its DOI metadata. The publisher’s full text was inaccessible from this session. Bradley’s [2011 paper, Definition 1.3](https://arxiv.org/pdf/1107.3854#page=4) defines the coordinate half-space coefficient. [Remark 2.2](https://arxiv.org/pdf/1107.3854#page=7) explicitly describes the 1994 example as satisfying ρ(2) = 0 and having full tail. This identifies the precise half-space convention independently of the 1994 PDF.
- The result here gives ρ′(2) = 0 even for interlaced coordinate slabs. It does not claim independence for arbitrary separated sets. In fact, the tail property forces ρ*(n) = 1 at every finite distance.
- [Yitzchak Shmalo’s December 2026 manuscript](https://doi.org/10.5281/zenodo.24987587) concerns a binary sequence with exponential ρ-mixing. It answers Bradley’s Question 3 about a double tail in dimension one. Exact independence after a gap of two in dimension one would force trivial tail.

## Where the proof could fail

1. **Free sites on boundary slices.** The four rectangles put the freely flippable bit at the midpoint of one side. On a boundary slice the rectangle can point inward. When one centre lies in a second footprint, the intersection has at least k+1 sites. For translated copies of the same pattern, equalities compare entries along a nonzero shift and give a forest. This rules out the false assumption that all overlap comparisons are pairwise independent. The zero rays ensure that flipping a free bit cannot change any large all-ones mark.
2. **Reuse of a mask.** Scales use independent random masks during the existence proof, but every translation of a single scale uses the same mask. A slice is still uniform after adding its competitors because the leading centre is extremal along that slice. Translates using the same row shift in one direction only. This gives a triangular linear part with diagonal one. The spacing rule bounds the number of competitors before taking a union bound. All masks are fixed once for the entire field.
3. **Infinite construction.** The density is defined on each finite rectangle using only squares it contains. A free flip preserves every activation decision in an expanded term. Averaging out a boundary line deletes exactly the factors using that line, proving consistency. Removing rows or columns also gives the normalization and interlaced independence assertions. There is no infinite product of densities.
4. **Transferring the independent-bit estimates.** Only the joint law of the pattern occurrences and large marks is transferred. The full bits do not remain independent. This distinction is needed to apply Borel–Cantelli to the separated bands of candidate centres.
5. **Recovery without seeing the missing bits.** For a fixed erased box, each successful distant square has linearly many witnesses per test. Only a bounded number can be spoiled by arbitrary changes inside the box. The search tests every filling, so success depends only on observed bits. A limsup over increasing boxes yields one version in the intersection of the outside σ-fields.
6. **Full support.** The altered density in Corollary 5.1 has only positive factors. Deleting one factor leaves a product of mean one by the same expansion and free-flip argument. This bounds the probability of an active but violated equation by the inverse fourth power of its radius. The sum over the relevant centres is finite, so the predictions are eventually correct.
7. **Scope.** The scales used in the proof can be extremely large. The masks exist by a probabilistic argument. No efficient numerical reconstruction algorithm or computable sequence of masks is asserted.

## Reproduction

Run the following commands in this directory with Python 3 and pdfLaTeX installed.

```sh
sha256sum -c SHA256SUMS
python3 check.py
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
```

The finite checks cover 34,316 ordered placements of the four concrete auxiliary patterns and all eight zero rays. They also check 8,191 triangular slice maps of widths up to 13 and evaluate the averaging identity for every assignment of a separate 4-by-3 example with two overlapping parity checks and seven possible omitted lines, with both the original and a strictly positive choice of density factors. The PDF compiles in six pages with resolved references. The proof has no Lean formalization.

## Literature search

On December 26, 2026 UTC, searches included Crossref, DataCite, arXiv, Hexagon, public GitHub repositories and the available Semantic Scholar citations to Bradley’s 1994 paper. Terms included Bradley, Burton, lattice half-spaces, tail field, 1-dependent, binary, finite-state and interlaced. I did not find a prior finite-state solution in the sources checked. This search does not establish priority.

