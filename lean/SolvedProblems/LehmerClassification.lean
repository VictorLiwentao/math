module

public import SolvedProblems.LehmerSufficiency
public import SolvedProblems.LehmerExclusions

@[expose] public section
namespace Lehmer

theorem pairs_iff (p : Code 2) (m : Fin 8) :
    homomesic (k := 2) p m ↔ pairMask m :=
  ⟨pair_mask_necessary p m,positive_pair p⟩

theorem triples_iff (p : Code 3) (m : Fin 16) :
    homomesic (k := 3) p m ↔ tripleMask p m :=
  ⟨triple_mask_necessary p m,positive_triple p⟩

end Lehmer
