import C30RTod5TheActualOuterAnnulusNeedsOnlyItsOwnNonpositiveFluxAndNeverRechartsTheStaticPartOfTheFilledMaximalGraph

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

variable {B:ℝ}

/-- A true Cartesian annular graph's ordinary and truncated tests
are integrable on the bounded annulus because the same genuine
larger physical room includes its closed radial boundary. No
regularity of the graph on the rounded join is used. -/
theorem c30rTod5_the_same_old_cartesian_annular_graph_makes_its_own_clipped_weak_pair_and_gradient_square_integrable
    (A K O:Set SpaceModel)(AO:A⊆K)(KO:K⊆O)(Am:MeasurableSet A)(Kc:IsCompact K)(Oo:IsOpen O)
    (u f:SpaceModel→ℝ)(B:ℝ)(Bp:0<B)
    (Uc:ContinuousOn u O)(Fc:ContinuousOn f O)
    (dc:ContinuousOn (fderiv ℝ u) O)
    (du:∀x∈A,DifferentiableAt ℝ u x):
    IntegrableOn (fun x=>if B< |u x| then f x else 0) A volume ∧
    IntegrableOn (fun x=>‖fderiv ℝ (actualOuterSignedHeightTruncation B u) x‖^2) A volume:=by
  let E:=O∩(fun y=>|u y|)⁻¹' Ioi B
  have Eo:IsOpen E:=(continuous_abs.comp_continuousOn Uc).isOpen_inter_preimage Oo isOpen_Ioi
  have AO':A⊆O:=AO.trans KO
  have p(x:SpaceModel)(hx:x∈A):x∈E↔B< |u x|:=⟨And.right,fun h=>⟨AO' hx,h⟩⟩
  have ann(f:SpaceModel→ℝ)(C:ContinuousOn f O):IntegrableOn (E.indicator f) A volume:=by
    have I:IntegrableOn f A volume:=((C.mono KO).integrableOn_compact Kc).mono_set AO
    exact I.indicator Eo.measurableSet
  have d':ContinuousOn (fun x=>‖fderiv ℝ u x‖^2) O:=dc.norm.pow 2
  refine ⟨(ann f Fc).congr_fun ?_ Am,(ann _ d').congr_fun ?_ Am⟩
  · intro x hx
    change (E.indicator f) x=(if B< |u x| then f x else 0)
    by_cases h : B < |u x|
    · rw [indicator_of_mem ((p x hx).2 h),if_pos h]
    · rw [Set.indicator_of_notMem (fun s=>h ((p x hx).1 s)),if_neg h]
  · intro x hx
    change E.indicator (fun x=>‖fderiv ℝ u x‖^2) x=‖fderiv ℝ (actualOuterSignedHeightTruncation B u) x‖^2
    rw [actualOuterGraph_same_signed_truncation_gradient B Bp u x (du x hx)]
    by_cases h : B < |u x|
    · rw [indicator_of_mem ((p x hx).2 h),if_pos h]
    · rw [Set.indicator_of_notMem (fun s=>h ((p x hx).1 s)),if_neg h]
      simp

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_old_cartesian_annular_graph_makes_its_own_clipped_weak_pair_and_gradient_square_integrable
