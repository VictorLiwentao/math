# A partial result on bounded-step induction in arithmetic

Wentao Li and ChatGPT (OpenAI) · Research draft · December 26, 2026

[Earlier argument](bounded-induction.md) · [Question and source record](target.json)

This extends the earlier synchronized interpretation to a larger class of induction formulas. The unrestricted Kreisel conjecture remains open here.

Let PA use Hilbert-style logical schemata and rules, the usual induction schema, a finite list of ordinary arithmetic and equality axioms with term instances, and no separate rule of arbitrary equality replacement. The logical substitution axioms instantiate arbitrary formulas with terms, with the usual restrictions on variables. The signature is zero, successor, addition, multiplication, and equality as a predicate.

Consider a free occurrence of the induction variable in a term in the induction formula, before substituting zero or successor. Its binary depth is the number of addition and multiplication nodes between it and the root of that side of its atomic equality. Its terminal successor run is the number of consecutive successor nodes immediately above this occurrence, stopping at the first binary node or the term root.

**Proposed restricted theorem.** Fix a formula A(x), and bounds k,b,d. Suppose every standard numeral instance A(n) has a proof of at most k lines in which each free occurrence of the induction variable in each induction formula has binary depth at most b **or** terminal successor run at most d. Then PA proves ∀x A(x).

In particular, arbitrarily deep binary terms can be used in induction with no restriction on their total number of successors. The remaining case allows induction occurrences with both quantities growing simultaneously. The argument also applies to the induction rule by reading it as the corresponding schema with modus ponens. It does not justify arbitrary unrestricted equality schemata.

## Proof outline

Suppose there is a model M of PA with ¬A(a). Since each standard instance is provable, a is nonstandard. We may pass to a countably saturated elementary extension.

### 1. Selecting aligned proofs

Take one proof for each natural number. As in the normalized proof analysis of Pudlák and Hrubeš, we can partition them into finitely many schemes recording the logical structure but leaving the individual terms unspecified. Here are details of the reduction.

For a fixed list of rules, premise references, and axiom types, introduce variables for the logical shapes of the lines and schematic formulas. Equality is represented by one nullary symbol, and the logical connectives and quantifiers by constructors with their usual arities. Term substitution preserves this shape. Equate shapes as required by the rules and by the final conclusion, using the actual logical shape of A. Ordinary first-order unification supplies a most general unifier in each solvable case. There are finitely many cases. In an actual proof, replace the subtrees substituted for remaining free shape variables by 0=0 everywhere. These replacements agree under every schematic identification and term substitution, and introduce no new free variables. The conclusion has fixed shape and is unchanged. With the number of binders and designated variable positions now bounded, all other variables can be uniformly replaced by zero. Rename the retained ones to a fixed finite list. Record their names, all term supports, all displayed term contexts in the conclusion and fixed axioms, and all substitution positions. Vacuous substitutions may use zero.

Call the maximal terms, inserted terms and terms exposed in these fixed contexts the slots. Include also the numeral n itself, the ordinary constructors, and the terms in the induction formulas before substitution. Expose in those induction formulas the binary tree down through binary depth b, recording every node of this finite prefix, after stripping the initial successor string at each node. A binary node at depth b has both children as additional slots at depth b+1, with no further exposure. Include every exposed subterm as a slot. There are only finitely many slots and shapes. In particular the roots of the slots after removing initial successors agree, including variable names.

Set H=2d+2. Use the finite truncation of nonnegative arithmetic to {0,1,…,H,∞}, where ∞ means any number bigger than H. Arithmetic operates by truncation, including 0 times ∞ equal to 0. Refine the schemes by the functions on this finite set induced by every slot and also by its version with the initial successors removed. The number of schemes remains finite. No additional exposure in the interior of terms is needed.

Associate to each proof the integer vector of all slot initial successor counts, together with 1 and n. On the ordinary natural numbers choose an ultrafilter containing every Presburger set satisfied by a in M. Such a filter exists because finite intersections contain a natural number by completeness of Presburger arithmetic. One of the finitely many proof schemes belongs to this filter. Each coordinate count on this scheme is either fixed on a filter member or tends to infinity along the filter.

The following selection detail is useful. Let W be a rational subspace of least dimension containing the proof vectors on a filter member. Further restrict to that member, taking all fixed counts at their constant values. Select a finite list of proofs whose vectors form a basis of W, in index order of selection, requiring every diverging coordinate to be above H and to increase by more than H between successive selections. This is possible since while the span is proper its preimage is not in the filter. The existential Presburger conditions saying that a vector is in W, has the fixed coordinates, first coordinates 1 and n and the diverging coordinates greater than a given standard integer, hold for a filter member of n. Hence M satisfies them at n=a. By saturation take a vector in W over M with those coordinates and all diverging coordinates above every standard integer.

Let r be the number of selected proofs. Express this vector as a rational linear combination of the basis vectors in M, with coefficients c_i. On signed integer r-tuples put

    L(z) = floor(Σ_i c_i z_i).

The column of ones has image one and the numeral column has image a. Let C be the additive monoid in M generated by the columns p of initial successor counts and the column of ones, with coefficients in M. For every p in C, L(p) equals its unrounded dot product, and L(z+p)=L(z)+L(p). Moreover p is either a constant vector, or each entry and L(p) exceed H and each successive entry exceeds the preceding entry by more than H. In the latter case L(p) also exceeds every entry, by the choices of the individual generators. All this is finite linear algebra and elementary arithmetic inside M.

### 2. Raw terms and delayed representatives

Use internally finite coded syntax in M. A raw coordinate is a ground arithmetic term, extended by leaves called markers. A marker stores a whole older r-tuple U of raw coordinates, a positive integer m, and an age k. It is written [U,m,k]. The older tuple is included in its code as an actual subexpression. Ages and all unary strings are coded by integers. Applying successor to a marker increases its age by one rather than adding a syntax node. On any other expression it increases the initial successor count. Write S^p u for componentwise application of an r-vector of successor counts.

For any slot T, apply the r concrete terms selected above to tuples of arguments by coordinatewise raw substitution. This is literal syntax substitution with the just-described rule for successive applications of S. In particular, it is associative even at markers. Every term substitution relation in the proof holds exactly in this raw syntax.

Next define a normalized coordinate N_i(u), keeping the index i of the coordinate being read. On ordinary nodes record successor runs. At a bare addition or multiplication, first normalize the children. If their truncated arithmetic output is at most H, replace that node by the corresponding numeral. Otherwise keep the binary node with its normalized children. For this test a normalized numeral has its truncated value and any retained binary node or visible marker counts as ∞. Put any initial successor string back after this operation. In particular any multiplication by a normalized zero becomes zero.

For a marker [U,m,k] with m>H set

* if 0≤k≤H, return the numeral k,
* if m≤k≤m+d, return N_i(S^(k−m) U_i),
* otherwise return the marker unchanged, with its full raw code.

These windows are disjoint. Recursive calls on an older target reduce the depth of nested markers. When there is a visible marker, treat its stored data as an opaque label, without normalizing the stored tuple. Evaluate all coordinates in this way to obtain N(u). Arbitrary ill-formed data can be assigned defaults. Only well-formed tuples defined below matter.

Define a nonnegative value V(u) from N(u) by the following algorithm on normalized tuples. Formulas involving L are evaluated in signed arithmetic in M.

* If no root is a visible marker, use the vector p of remaining initial successor counts. When the stripped roots are all the same binary operation, apply that operation to the recursively computed values of the two child tuples and take the maximum of the result and H+1. When all stripped roots are zero use contribution zero. For other mixtures use H+1. Add L(p) to the contribution, taking maximum with zero if needed.
* If there is a visible marker at a root, choose one with greatest nesting depth, using any fixed tie rule. Write U,m for its stored data. Recover an age vector K. A coordinate with this same target and stored m at the root gives its visible age. At every other coordinate look for the unique t in [0,d] whose N_i(S^t U_i) equals the normalized coordinate, and set K_i=m+t. Use any nonnegative default for failed or ambiguous lookups. Return max(0,L(K)).

Here and below the recursive computation at a child of a normalized tree reads the normalized child directly. It does not require that the child tuple itself be an element of the domain.

The domain D is generated by the following finite rules inside M.

1. Apply any slot to elements of D, including nullary slots.
2. For U in D of value m>H, insert the constant tuple of markers [U,m,0].

Include the ordinary constructors among the slots, so all numerals occur. Equivalently, membership in D asks for the existence of an internally finite derivation by these rules. This is a definable domain. In proofs by induction on those derivations, all intermediate computations, including the value test for rule 2, use the fixed preceding algorithms, without circular dependence on D.

### 3. Verification of the marker algorithm

We prove the following assertions by induction on the construction of a domain element u.

1. The truncated values of the coordinates of N(u) all coincide with the truncation of V(u).
2. For p in C, V(S^p u)=V(u)+L(p). The normalized coordinates of S^p u also have the corresponding truncated value.
3. In each coordinate, the d+1 expressions N_i(S^t u_i), 0≤t≤d, are distinct.
4. A tuple with a marker at its raw root has the form [U,m,K_i] in every coordinate, with the same older U, m=V(U)>H, K in C. Its value is L(K). If K is constant k≤H the normalized tuple consists of the numerals k. If K is constant m+t with 0≤t≤d the normalized tuple is N(S^t U).

First check the marker case, including addition of an arbitrary p in C to its age vector. Write K for the resulting vector. If an entry is at most H then K is constant by separation of the generators. The normalized age then gives L(K) directly. If every entry is in the terminal window, K is again constant, since its spread is at most d. The induction hypothesis on U computes V(S^t U)=m+t. In all other cases either every root is visible or there are visible roots and some coordinates in the terminal window. Each marker exposed from inside U has smaller nesting depth than the outer visible marker. Thus the deepest marker rule recovers U,m, and the uniqueness assertion for U recovers every hidden terminal age. All coordinates have truncated value ∞ in this case, since the visible ages exceed H and U has value above H. This proves the value and shift formulas for markers. For uniqueness on a shift interval of length d, visible ages are distinct and cannot equal a terminal image of lower nesting depth. Two ages in the same low or terminal window give distinct images by direct computation or by the induction hypothesis on U. A low image is a numeral at most H, whereas a terminal image has truncated value ∞. This gives the third assertion too.

For an ordinary slot, if the stripped root is a variable, the output merely adds an initial shift in C to an argument. An older marker stays in the marker case just verified, with its earlier target. For a non-marker raw root, the initial shift adds to the ordinary numeral or to the count on a retained binary node, so the formulas persist. The uniqueness assertion on any d-step interval with an ordinary root follows by inspecting its leading successor count.

If the stripped root is zero or a binary operation, the aligned truncated functions of the stripped slot, applied to the truncated argument values, agree in every coordinate. To justify this assertion even for deep occurrences of slots with marker arguments, observe that N_i(S^q u_i) has truncated output equal to truncated argument plus q for **every** nonnegative integer q, not just q in C. For a marker this follows from the two windows and the fact that every terminal image is high. For a non-marker it follows from the definition. This observation holds coordinate by coordinate. Consequently a small stripped output is folded to the same numeral in all coordinates, while a high stripped output retains the same binary operation at all roots. The value algorithm before putting back the initial slot shift gives exactly that small numeral or a value above H, respectively. The initial slot shift and any additional shift in C preserve all the assertions by linearity and separation. In applying the coordinate observation to an older target U with V(U)>H use the strengthened assertion at the previous induction stage that its arbitrary coordinate shifts remain high. The same proof gives that strengthening for the new element.

This proves the assertions. For ordinary constructors with inputs in D, the two children used by the value algorithm really are the normalized coordinates of those inputs. If their true sum or product is high, the maximum with H+1 makes no change, and otherwise normalization has already given the correct numeral. Thus V induces exactly ordinary zero, successor, addition and multiplication and maps D onto M.

### 4. The inductive step

Interpret the proof formulas with quantifiers ranging over D and atomic equality as equality of V values. Logical rules are valid since raw substitution is exact. The finite arithmetic and equality axioms are valid since the displayed contexts act on V by the ordinary constructors. The proof has used no congruence principle for arbitrary hidden term slots.

Consider one aligned induction formula B(x), holding its parameters fixed. For U in D with m=V(U)>H write Z(k) for the tuple [U,m,k]. These tuples belong to D for all k in M by successor iteration inside M. Then

    B(Z(0)) ↔ B(0),       B(Z(m)) ↔ B(U).

Indeed in the unexposed portions of B every occurrence of x has terminal successor run at most d. At each such occurrence normalization of S^p Z(0) is the appropriate numeral p, and normalization of S^p Z(m) agrees exactly with normalization of S^p U, coordinate by coordinate. Normalization of enclosing binary nodes therefore gives identical normalized raw subterms. For occurrences of smaller binary depth the explicitly exposed nodes instead act on V by the corresponding arithmetic operations and initial shifts from C, including at leaves. The values agree at the two endpoints by Section 3. Together these facts prove both equivalences for atomic formulas and hence also for formulas with connectives and quantifiers, including when other variables are assigned arbitrary elements of D.

If u has ordinary raw root and value v≤H, all normalized coordinates are the numeral v. Any further raw unary shift at this root normalizes to the numeral with that extra shift. The same argument gives B(u)↔B(the numeral v). If u has a marker at its raw root and v≤H, Section 3 makes it exactly Z(v) for some older target of value above H.

Now if B(0) holds and B(x) implies B(Sx) throughout D, induction in M on the definable formulas B(the numeral k) and B(Z(k)) gives both for every k. Each ordinary low-value u, each low-value marker tuple, and each high-value U is covered by the preceding paragraph or the endpoint equivalences. This proves the full induction instance in the interpretation.

All proof lines are thus valid. At the conclusion the aligned numeral has value a, and the remaining context is the fixed formula A with quantifiers on the domain surjecting onto M. Hence M satisfies A(a), a contradiction.

### Why the full question is still open in this approach

The threshold H has to be fixed **before** the finite scheme and the finite proof family are chosen. The argument uses agreement of functions into the finite truncation at H. Taking H to dominate all shifts in a family chosen earlier does not ensure this agreement. For example the tuple of numeral instances itself may then have several different small truncated values. The present proof therefore does not cover terminal runs growing without bound at unbounded binary depth.

### Related sources

* P. Pudlák, *The Lengths of Proofs*, sections 4.2–4.4, especially pp. 571–573, https://users.math.cas.cz/~pudlak/length.pdf.
* P. Hrubeš, *Theories very close to PA where Kreisel's conjecture is false*, Journal of Symbolic Logic 72 (2007), 123–137, doi 10.2178/jsl/1174668388, especially the observation on weak identity and induction.
* P. Hrubeš, *Kreisel's conjecture with minimality principle*, Journal of Symbolic Logic 74 (2009), 976–988, doi 10.2178/jsl/1245158094, especially the characteristic equations method.
* M. Piazza, *A finite algebraic target theorem for Kreisel's conjecture*, Archive for Mathematical Logic 65 (2026), 905–924, doi 10.1007/s00153-026-01029-z. The comparison uses only the abstract.
