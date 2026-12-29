import SolvedProblems.CompactDyadicMagnitude
import SolvedProblems.CompactDyadicPositive
import SolvedProblems.FiniteMomentTheoremB
import SolvedProblems.MadimanStrict
import SolvedProblems.SharpPower
import SolvedProblems.SharpJoinEquality
import SolvedProblems.SharpExpEquality
import SolvedProblems.SibsonEntropy

/-! From lean/, build the eight modules above, then run
    lake env lean verification/December29.lean

The statements below come directly from the implementation modules.
The comparison files for the earlier release are unchanged. -/

#check OnePointGap.Dyadic.quantitative_gap
#print axioms OnePointGap.small_scale_gap
#print axioms OnePointGap.Dyadic.quantitative_gap
#print axioms OnePointGap.Dyadic.strict_energy

#print FiniteMomentLaw.Higher.Family
#check FiniteMomentLaw.Higher.theorem_B
#print axioms FiniteMomentLaw.finite_moment_nonuniqueness
#print axioms FiniteMomentLaw.planar_cube
#print axioms FiniteMomentLaw.Higher.theorem_B
#print axioms FiniteMomentLaw.Higher.Family.law_probability
#print axioms FiniteMomentLaw.Higher.Family.law_moments
#print axioms FiniteMomentLaw.Higher.Family.law_depth
#print axioms FiniteMomentLaw.Higher.Family.law_readout
#print axioms FiniteMomentLaw.Higher.Family.law_injective
#print axioms FiniteMomentLaw.Higher.Family.dist_le

#check RectangleMagnitude.euclidean_min
#check RectangleMagnitude.explicit_lp
#check RectangleMagnitude.strictly_convex_rectangles
#print axioms RectangleMagnitude.euclidean_min
#print axioms RectangleMagnitude.explicit_lp
#print axioms RectangleMagnitude.Windows.norm_gap
#print axioms RectangleMagnitude.strictly_convex_rectangles

#check IsotropicRadius.radial_profile
#check RadiusSections.power_section
#check IsotropicRadius.Cubical.exponential_equality
#check IsotropicRadius.Join.section_equality
#print axioms IsotropicRadius.density_theorem
#print axioms IsotropicRadius.radial_profile
#print axioms RadiusSections.section_density
#print axioms RadiusSections.section_lower
#print axioms RadiusSections.relative_section
#print axioms RadiusSections.power_section
#print axioms IsotropicRadius.Cubical.exponential_equality
#print axioms IsotropicRadius.Join.section_equality
#print axioms IsotropicRadius.sharpness
#print axioms IsotropicRadius.section_sharpness

#check RadialMixture.planar_independent
#check RadialMixture.analytic_supermodular_iff
#check RadialMixture.Sibson.planar_sibson
#check RadialMixture.Sibson.finite_sibson
#check RadialMixture.Sibson.mutual_kl
#print axioms RadialMixture.profile_contraction
#print axioms RadialMixture.planar_profiles
#print axioms RadialMixture.planar_independent
#print axioms RadialMixture.analytic_supermodular_iff
#print axioms RadialMixture.Sibson.planar_sibson
#print axioms RadialMixture.Sibson.finite_sibson
#print axioms RadialMixture.Sibson.mutual_kl
#print axioms RadialMixture.Sibson.finite_capacity
#print axioms RadialMixture.Sibson.order_zero
#print axioms RadialMixture.Sibson.major_power_gt
#print axioms RadialMixture.Sibson.major_power_lt
#print axioms RadialMixture.Sibson.shannon
#print axioms RadialMixture.Sibson.support_order
#print axioms RadialMixture.Sibson.peak_order
