import C30RTod5TheSamePhysicalTemporalConeSurvivesTheActualAffineRindlerDepthRebaseWithoutChangingItsTime

namespace EMClassification.Tod4
open Set Filter Function Topology
open Tod3.RestHarmonic
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

/-- The original positive-gravity clock is never reselected during
the Rindler change. Its depth becomes (old depth + log(κ/2))/2. -/
theorem c30rTod5_the_original_stationary_clock_on_a_true_positive_gravity_collar_keeps_its_actual_aperture_in_the_new_rindler_depth
    (adm:RestActualOriginalPhysicalEndReceipt H τ){Y:Type*}[TopologicalSpace Y]
    (e k:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×Y))
    (same:k.source=e.source)(b:ℝ)(depth:∀q,(k q).1=((e q).1+b)/2)
    (w:ℝ)(wp:0<w)(l:ℝ)
    (old:C30RTod5ActualDeepEndClock adm {q|q∈e.source∧Real.exp (-(e q).1)<w} (fun q=>(e q).1)) :
    ∃ a>l,∃ now:C30RTod5ActualDeepEndClock adm {q|q∈k.source∧a<(k q).1} (fun q=>(k q).1),
      now.t=old.t :=by
  let a:=max (l+1) ((-Real.log w+b)/2)
  have al:l<a:=(lt_add_one l).trans_le (le_max_left _ _)
  let W:={q:OrbitSpace H.flow H.outside|q∈k.source∧a<(k q).1}
  have into:W⊆{q|q∈e.source∧Real.exp (-(e q).1)<w}:=by
    intro q h
    have aQ:(-Real.log w+b)/2<(k q).1:=(le_max_right _ _).trans_lt h.2
    refine ⟨same ▸ h.1,?_⟩
    rw [←Real.exp_log wp]
    apply Real.exp_lt_exp.mpr
    linarith only [depth q,aQ]
  have physical:∀q∈W,(k q).1=(1/2)*(e q).1+b/2:=by intro q _;rw [depth];ring
  let now:=c30rTod5_the_actual_affine_change_of_end_depth_keeps_the_identical_physical_clock_and_its_uniform_temporal_cone
    adm old into (1/2) (b/2) (by norm_num) physical
  exact ⟨a,al,now,rfl⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_stationary_clock_on_a_true_positive_gravity_collar_keeps_its_actual_aperture_in_the_new_rindler_depth
