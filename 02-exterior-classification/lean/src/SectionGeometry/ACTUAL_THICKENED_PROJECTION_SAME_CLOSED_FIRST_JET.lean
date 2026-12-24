import TOD4_S1_ACTUAL_TEMPORAL_AUXILIARY_EXP_TRUE_JOINT_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- Extending the same displacement off a physically open side
does not alter the value or first jet of the resulting projection
on the actual closure of that side. -/
theorem actualS1_true_thickened_projection_keeps_original_closed_side_first_jet
    (f g : SpaceTimeModel→SpaceTimeModel) (U O : Set SpaceTimeModel)
    (Uo : IsOpen U) (Oo : IsOpen O) (UO : U⊆O)
    (fS : ContDiffOn ℝ ∞ f O) (gS : ContDiffOn ℝ ∞ g O)
    (same : EqOn f g U) (x : SpaceTimeModel) (X : x∈O) (XU : x∈closure U) :
    f x=g x ∧ fderiv ℝ f x=fderiv ℝ g x := by
  let _ : (𝓝[U] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp XU
  have F := (fS.continuousOn x X).mono UO
  have G := (gS.continuousOn x X).mono UO
  have E : f=ᶠ[𝓝[U] x] g := mem_of_superset self_mem_nhdsWithin same
  refine ⟨tendsto_nhds_unique F (G.congr' E.symm),?_⟩
  have FD : ContinuousOn (fderiv ℝ f) O :=
    (fS.fderiv_of_isOpen Oo (m:=0) (by simp)).continuousOn
  have GD : ContinuousOn (fderiv ℝ g) O :=
    (gS.fderiv_of_isOpen Oo (m:=0) (by simp)).continuousOn
  have D : (fderiv ℝ f)=ᶠ[𝓝[U] x] fderiv ℝ g := by
    filter_upwards [self_mem_nhdsWithin] with y Y
    exact (same.eventuallyEq_of_mem (Uo.mem_nhds Y)).fderiv_eq
  exact tendsto_nhds_unique ((FD x X).mono UO) (((GD x X).mono UO).congr' D.symm)

theorem actualS1_closed_side_same_thickened_projection_is_local_smooth_diffeomorphism
    (f g : SpaceTimeModel→SpaceTimeModel) (U O : Set SpaceTimeModel)
    (Uo : IsOpen U) (Oo : IsOpen O) (UO : U⊆O)
    (fS : ContDiffOn ℝ ∞ f O) (gS : ContDiffOn ℝ ∞ g O)
    (same : EqOn f g U) (x : SpaceTimeModel) (X : x∈O) (XU : x∈closure U)
    (L : SpaceTimeModel≃L[ℝ]SpaceTimeModel) (D : HasFDerivAt f L.toContinuousLinearMap x) :
    ∃ e : OpenPartialHomeomorph SpaceTimeModel SpaceTimeModel,
      (∀ y,e y=g y) ∧ x∈e.source ∧ f x∈e.target ∧ ContDiffAt ℝ ∞ e.symm (f x) := by
  obtain ⟨val,der⟩ := actualS1_true_thickened_projection_keeps_original_closed_side_first_jet
    f g U O Uo Oo UO fS gS same x X XU
  have GS := gS.contDiffAt (Oo.mem_nhds X)
  have GD : HasFDerivAt g L.toContinuousLinearMap x := by
    rw [←D.fderiv,der]
    exact (GS.differentiableAt (by simp)).hasFDerivAt
  let e := GS.toOpenPartialHomeomorph g GD (by simp)
  refine ⟨e,fun _=>rfl,GS.mem_toOpenPartialHomeomorph_source GD (by simp),?_⟩
  rw [val]
  exact ⟨GS.image_mem_toOpenPartialHomeomorph_target GD (by simp),GS.to_localInverse GD (by simp)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_thickened_projection_keeps_original_closed_side_first_jet
#print axioms EMClassification.Tod4.actualS1_closed_side_same_thickened_projection_is_local_smooth_diffeomorphism