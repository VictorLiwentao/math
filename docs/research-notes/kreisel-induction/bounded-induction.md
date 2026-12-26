# Synchronized interpretations for a restricted Kreisel problem

Wentao Li and ChatGPT (OpenAI) · December 25, 2026 · [Extension and scope](README.md)

Consider PA with Kleene-style Hilbert rules and a finite list of arithmetic and equality axioms (allowing term instances), with the ordinary induction scheme. Equality is a predicate, with no logical substitution rule. If equality substitution for arbitrary formulas is added as a separate scheme, impose the restriction below also on the variable being replaced in those schemes.

For a term and a variable occurrence in it, count the ancestors labeled by addition or multiplication. Successors do not count. The resulting number will be called the binary depth of that occurrence. Compute depth relative to the whole left or right term of the atomic equality in question.

**Restricted theorem.** Suppose there are constants k and b such that for each n the sentence A(S^n 0) has a proof in at most k lines, and in every induction formula B(x) used by that proof each free occurrence of its induction variable x has binary depth at most b. Then PA proves ∀x A(x).

There is no depth restriction on parameters, on witness terms used for quantifier instantiation, on formulas in logical cuts or on ground terms. Even in B itself, a single brother subtree attached to the path leading to x may be arbitrarily large. What is bounded is the number of binary operations on that path.

A stronger conclusion holds. For fixed A,k,b, there is a Presburger set P of natural numbers containing every n with such a proof, for which PA proves ∀x(P(x) → A(x)). No effective uniform extraction of P is claimed.

## 1. Aligning proofs

Choose proofs as above for any set of indices under consideration. A proof is allowed to be pruned by replacing superfluous subformulas with 0=0. There are finitely many resulting patterns when the internal syntax of terms is ignored. Here are details justifying this familiar normalization.

For a fixed choice of rule or axiom at each line and of premise references, introduce unknowns for the logical shapes of lines and of the schematic formulas in rule and axiom occurrences. Build shapes using the connective and quantifier symbols, ignoring variable names, with one nullary symbol for all atomic formulas. Substitution at the term level leaves the shape unchanged. Equate the shapes prescribed by the rules, axioms and final formula. This is a finite system of ordinary first-order unification equations depending only on k and the shape of A. There are finitely many such systems. Use a most general unifier for each solvable system. In an actual proof, the remaining variables of this unifier are instantiated by further logical shapes. Replace each such entire subtree by the closed formula 0=0. Corresponding replacements agree through every schema and every substitution. Freeness and noncapture requirements are preserved, and the final formula is unchanged. No new occurrence of an induction variable is introduced. See Pudlák, *The Lengths of Proofs*, §§4.2–4.3 for this technique.

There are now boundedly many binders and explicitly named variables in rule, axiom and schema slots. Variables outside this list and the final formula can all be replaced uniformly by 0, including in instantiating terms. Renaming the others gives a fixed finite list. Retain as part of the pattern all the named variables, supports of terms, and all data about the formulas and term substitution slots of the proof schemes. Thus a pattern fixes, among other things, which terms are related by substitution, without assigning them a fixed internal syntax. In any fixed finite arithmetic axiom or in A itself, record the ordinary small term contexts and separately the terms inserted into them. In an induction instance record B(x) before substitution, and the terms inserted into it. Vacuous quantifier instantiations can use witness 0.

For each maximal term in these data, including the separate instantiating terms, record the first symbol left after its initial successors are stripped, including the name in case of a variable. For terms in induction formulas expose further nodes where needed. At each binary operation on a path to a free occurrence of the induction variable, record the operation, continue along every child containing such an occurrence and record the first nonsuccessor symbol also for any side term where we stop. This is bounded by a finite binary tree of depth b. Include the analogous exposure for the optional arbitrary equality schemes. There are still only finitely many patterns.

For a given nonempty pattern the numerical profile of a proof is a finite vector
`v=(1,n,p_1,...,p_h)`.
Here each p records the length of the initial successor run of one recorded term or exposed subterm. Include the lengths of the explicitly inserted numeral and of any auxiliary ordinary constructors required by fixed contexts. None of these entries are bounds on the rest of the term.

## 2. A Presburger envelope

Choose finitely many actual proofs of this pattern whose vectors v₁,...,vᵣ form a basis of the rational span of all profiles of the pattern. Let P_pattern consist of all n for which there are nonnegative integers p_j and rational coefficients c_i with
`(1,n,p_1,...,p_h) = Σ_i c_i v_i`.
This is Presburger, since it suffices to impose the integer linear equations defining the rational subspace and quantify over the nonnegative p_j. The coefficients, if needed, can be recovered by a fixed rational linear map. The union P of the finitely many envelopes contains the indices under consideration.

Take any model M of PA and an element a satisfying this envelope in it. Work inside M with the coefficients c_i (possibly negative) for a profile whose second entry is a. Define
`L(z₁,...,zᵣ)=floor(Σ_i c_i z_i)`
on signed integer vectors. All arithmetic and coding here is definable in M, with parameters. For each column p of recorded successor lengths across the r proofs, L(p) is a nonnegative integer and
`L(z+p)=L(z)+L(p)`
for every z, because the unrounded dot product with p is integral. The column of ones has image 1 and the numeral column has image a.

## 3. The interpretation

Inside M, code r-tuples of finite ground syntax trees whose nodes carry signed integer labels. Each node is 0, + or × with its ordinary arity. A label stands for the number of successors above this node. The signed labels are a bookkeeping convention. Ordinary terms have only nonnegative labels. Write S^p U for the tuple obtained by adding the vector p to the root labels of U.

Recursively define a signed value V(U). Add L of the root-label vector to the following contribution.

* If all roots are +, use max(0, V(left)+V(right)), where the child tuples are taken componentwise.
* If all roots are ×, use max(0, V(left)·V(right)).
* Otherwise use 0.

This is a definable computation by ordinary finite recursion on codes inside M. Truncation is needed only to make the contribution nonnegative for arbitrary unsynchronized subtrees. The domain D consists of tuples with V≥0. Equality means equality of the V values. Every element of M is represented, using repeated equal labels on 0. For tuples in D, the componentwise constructors 0, S, +, × induce exactly their usual arithmetic on V. This follows because the children of an ordinary application belong to D and the column of ones shifts V by one.

For each aligned term slot T with variables, interpret T on D by substituting tuples componentwise into the r actual terms in the chosen proofs, in each coordinate adding successor counts at substitution boundaries. Crucially this raw substitution respects all the syntactic identities between the slots, even though V itself need not be compatible with substitution inside an arbitrary tuple. An aligned slot always maps into D. Indeed, if the stripped roots are all the same variable, substitution adds its nonnegative recorded shift to the input value. Otherwise its recorded shift is nonnegative and the recursive contribution is nonnegative. This applies also to the exposed subterms.

Evaluate aligned formulas in the usual way with quantifiers ranging over D and atomic equalities evaluated by V. Logical rules and quantifier instantiations are sound by the raw substitution observation. The fixed arithmetic axioms and finite equality axioms are sound because their visible arithmetic contexts act on values exactly as in M. This argument does not assume congruence for arbitrary aligned slots.

For induction, B(x) depends on x only through V(x), with other parameters held fixed. In an atomic term, follow the exposed tree from its leaves. Each side term is independent of x, a variable leaf with its recorded shift acts as an ordinary translation on V(x), and each exposed + or × operates on nonnegative child values, followed by its recorded shift. Thus the assertion holds for atomic formulas and hence for formulas with connectives and quantifiers. Any extra equality schemes with the indicated exposure are sound for the same reason. Since the truth predicate for the single aligned formula B is definable in M, it gives a definable property on the numbers in M. The induction axiom for this property in M proves the required induction in D. All side conditions of the original proof rules hold in the common pattern.

Consequently every proof line is valid in this interpretation. At the last line we have an ordinary fixed context A applied to the aligned numeral, whose value is a. Since V maps D onto M, this means M satisfies A(a). Model completeness is not required. Ordinary completeness of first-order logic gives PA ⊢ ∀x(P(x) → A(x)). If all standard n have the prescribed proofs, P contains every natural number, so PA proves ∀x P(x) by completeness of Presburger arithmetic. This proves the restricted theorem.

## 4. The remaining gap

The signed labels give a useful exact description of the issue for the unrestricted problem. Every tuple of positive value has an actual componentwise predecessor in D, obtained by subtracting one from every root label. Thus even with no depth restriction the inductive step works for arbitrary aligned formulas. More precisely, if a definable property of tuples is closed under componentwise successor and holds for **all** tuples of value zero, the least numerical value of a counterexample gives an immediate contradiction. The ordinary induction premise only supplies the property at the distinguished tuple 0. The proof above uses the exposure hypothesis to get the missing implication for these zero representatives.

Without that hypothesis the zero representatives really can be distinguished in this construction. For two coordinates take c₁=c₂=1/2 and the aligned slot T with T₁(x)=x+1 and T₂(x)=(x+2)+1. At the distinguished zero, the left child roots disagree, so V(T)=1. At the tuple x=(0+0,0), of the same value zero, the left child roots now agree and its right child contributes floor((0+2)/2)=1, so V(T)=2. This is an illustration of failure of the unrestricted method. The two terms belong to different patterns under the prescribed exposure. It gives no counterexample to Kreisel's conjecture.

The characteristic-equation approach is related to P. Hrubeš, *Kreisel's conjecture with minimality principle*, JSL 74 (2009), 976–988, doi:10.2178/jsl/1245158094. The signed simultaneous interpretation uses a different construction and addresses ordinary induction subject to the stated restriction.
