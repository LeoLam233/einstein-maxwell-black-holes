import TOD4_GRAPH_ACTUAL_ANGLE_PAIR_DERIVATIVES_R2
import TOD2_NORM_ORIGINAL_GLOBAL_KILLING_SKEW_R2

/-! A non-transverse Killing field restricted to the very same
spacelike graph still has an exact pulled covariant Hessian.
The only change of its two ambient derivative slots is the true
ambient acceleration of the graph tangent. -/
namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap
open scoped Topology ContDiff BigOperators
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actualGraph_Killing_pullback_first_by_same_immersion
    (G : Cov2) (T : SpaceTimeModel→SpaceTimeModel) (j : E→SpaceTimeModel)
    (x a : E) (dj : DifferentiableAt ℝ j x) (dt : DifferentiableAt ℝ T (j x)) :
    normCutPullNabla G j (T∘j) x a=normChartNabla G T (j x) (fderiv ℝ j x a) := by
  unfold normCutPullNabla normChartNabla
  rw [(dt.hasFDerivAt.comp x dj.hasFDerivAt).fderiv]
  rfl

set_option maxHeartbeats 1700000 in
theorem actualGraph_Killing_pullback_second_keeps_actual_acceleration
    (G : Cov2) (T : SpaceTimeModel→SpaceTimeModel) (j : E→SpaceTimeModel)
    (x a b : E) (jC : ContDiffAt ℝ (1+1) j x)
    (d : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ j y ∧ DifferentiableAt ℝ T (j y))
    (kC : DifferentiableAt ℝ (normChartNablaAsLinear G T) (j x)) :
    normCutPullNabla G j (fun y=>normCutPullNabla G j (T∘j) y b) x a=
      normChartNablaTwo G T (j x) (fderiv ℝ j x a) (fderiv ℝ j x b)+
      normChartNabla G T (j x) (immersionSecond G j x a b) := by
  let U := fderiv ℝ j x a
  let X := fun y=>fderiv ℝ j y b
  let B := X x
  let K := normChartNablaAsLinear G T
  have dX : DifferentiableAt ℝ X x :=
    ((jC.fderiv_right (m:=1) (by simp)).differentiableAt (by decide)).clm_apply (differentiableAt_const _)
  have EQ : (fun y=>normCutPullNabla G j (T∘j) y b)=ᶠ[𝓝 x] (fun y=>K (j y) (X y)) :=
    d.mono (fun y Y=>actualGraph_Killing_pullback_first_by_same_immersion G T j y b Y.1 Y.2)
  rw [norm_cut_pull_nabla_congr G j _ _ x a EQ]
  have kD : DifferentiableAt ℝ K (j x) := kC
  have h := ((kD.hasFDerivAt.comp x (d.self_of_nhds.1).hasFDerivAt).clm_apply dX.hasFDerivAt).fderiv
  have h' := (kD.hasFDerivAt.clm_apply (hasFDerivAt_const (c:=B) (j x))).fderiv
  have R : fderiv ℝ (fun y=>normChartNabla G T y B) (j x) U=
      (fderiv ℝ K (j x) U) B := by
    change fderiv ℝ (fun y=>K y B) (j x) U=_
    rw [h']
    simp only [comp_zero,zero_add,flip_apply]
  have E : immersionSecond G j x a b=fderiv ℝ X x a+chartGamma G (j x) U B := by
    rw [immersionSecond_apply]
    have dJ : DifferentiableAt ℝ (fderiv ℝ j) x :=
      ((jC.fderiv_right (m:=1) (by simp)).differentiableAt (by decide))
    have D := (dJ.hasFDerivAt.clm_apply (hasFDerivAt_const (c:=b) x)).fderiv
    change fderiv ℝ X x=_ at D
    rw [D]
    simp only [comp_zero,zero_add,flip_apply,U,B,X]
  unfold normCutPullNabla normChartNablaTwo
  change fderiv ℝ (fun y=>K (j y) (X y)) x a+chartGamma G (j x) U (K (j x) B)=
    (fderiv ℝ (fun y=>normChartNabla G T y B) (j x) U+
      chartGamma G (j x) U (K (j x) B))-K (j x) (chartGamma G (j x) U B)+
      K (j x) (immersionSecond G j x a b)
  change fderiv ℝ (fun y=>K (j y) (X y)) x=_ at h
  rw [E,R,h]
  simp only [ContinuousLinearMap.comp_apply,_root_.add_apply,map_add,Function.comp_apply,flip_apply,U,B]
  abel

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_Killing_pullback_first_by_same_immersion
#print axioms EMClassification.Tod4.actualGraph_Killing_pullback_second_keeps_actual_acceleration
