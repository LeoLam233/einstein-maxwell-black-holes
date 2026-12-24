import integration_tod3.RestActualFullPhysicalLogExpansion

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
open EMClassification.Tod3.RestHarmonic
noncomputable section

/-- The actual normalized scalar twist inherits all true Cartesian
logarithmic decay from its same corrected physical differential.
Only the already proved zeroth-order radial normalization is used. -/
theorem actualOuter_same_normalized_twist_all_words_from_own_signed_differential
    (R : ℝ) (ψ : SpaceModel→ℝ) (D : Ix3→SpaceModel→ℝ)
    (H : restActualOrdinaryLogRate ψ 2)
    (E : ∀ i,EqOn (graphDir (endUnitAxis i) ψ) (D i) (restActualExteriorOpen R))
    (L : ∀ i (J : List Ix3),restActualOrdinaryLogRate (restTrueCartesianIterated J (D i)) (J.length+3)) :
    ∀ I : List Ix3,restActualOrdinaryLogRate (restTrueCartesianIterated I ψ) (I.length+2) := by
  intro I
  cases h : I.reverse with
  | nil =>
    have A : I=[] := by rw [←List.reverse_reverse I,h,List.reverse_nil]
    rw [A]
    exact H
  | cons i J =>
    have A : I=J.reverse++[i] := by rw [←List.reverse_reverse I,h,List.reverse_cons]
    obtain ⟨S,C,C0,Cq⟩ := L i J.reverse
    refine ⟨max R S,C,C0,fun x X=>?_⟩
    have XX : x∈restActualExteriorOpen R := (le_max_left _ _).trans_lt X
    have F := rest_actual_repeated_Cartesian_congr_open (restActualExteriorOpen R)
      (rest_actual_exterior_isOpen R) _ _ (E i) J.reverse XX
    rw [A,restTrueCartesianIterated_append_one,F,List.length_append,List.length_singleton]
    exact Cq x ((le_max_right _ _).trans_lt X)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_normalized_twist_all_words_from_own_signed_differential
