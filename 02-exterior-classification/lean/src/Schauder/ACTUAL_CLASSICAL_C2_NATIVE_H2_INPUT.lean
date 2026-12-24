import TOD4_SCHAUDER_ACTUAL_NORMALIZED_SMOOTH_ABSORBED_R2

/-! On a strictly smaller closed physical ball, the genuine C²
height supplies exactly the local L² and the two levels of tested
weak jets of that same height. No information outside the larger
smooth chart is used. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff ENNReal
noncomputable section

theorem actualGraph_classical_C2_supplies_same_local_L2_and_weak_jets
    (z : SpaceModel) (r R : ℝ) (rR : r<R) (u : SpaceModel→ℝ)
    (uc : ContDiffOn ℝ 2 u (ball z R)) :
    let μ := (volume : Measure SpaceModel).restrict (ball z r)
    let V := fun j : Ix3=>graphDir (endUnitAxis j) u
    let W := fun i j : Ix3=>fun y=>graphCoreHessian u y i j
    MemLp u 2 μ ∧ (∀ j,MemLp (V j) 2 μ) ∧ (∀ i j,MemLp (W i j) 2 μ) ∧
      (∀ j,TestedWeakDerivative volume (actualGraphAffineBall z r) (endUnitAxis j) u (V j)) ∧
      (∀ i j,TestedWeakDerivative volume (actualGraphAffineBall z r) (endUnitAxis i) (V j) (W i j)) := by
  intro μ V W
  let O := actualGraphAffineBall z r
  have cb : closedBall z r⊆ball z R := closedBall_subset_ball rR
  have ob : (O : Set SpaceModel)⊆ball z R := ball_subset_ball rR.le
  have vc (j : Ix3) : ContDiffOn ℝ 1 (V j) (ball z R) :=
    (uc.fderiv_of_isOpen isOpen_ball (by norm_num : (1:WithTop ENat)+1≤2)).clm_apply contDiffOn_const
  have wc (i j : Ix3) : ContinuousOn (W i j) (ball z R) :=
    ((vc j).fderiv_of_isOpen isOpen_ball (by norm_num : (0:WithTop ENat)+1≤1)).continuousOn.clm_apply continuousOn_const
  have lp (f : SpaceModel→ℝ) (h : ContinuousOn f (ball z R)) : MemLp f 2 μ := by
    obtain ⟨K,k⟩ := (isCompact_closedBall z r).exists_bound_of_continuousOn (h.mono cb)
    exact actualGraph_local_measured_L2_from_true_closedBall_bound z r K f (h.mono cb)
      (fun x X=>by simpa only [Real.norm_eq_abs] using k x X)
  have read (f : SpaceModel→ℝ) (h : ContDiffOn ℝ 1 f O) (i : Ix3) :
      TestedWeakDerivative volume O (endUnitAxis i) f (graphDir (endUnitAxis i) f) := by
    intro φ hφ
    have Z := actualGraph_integrate_smooth_flux_on_test O (endUnitAxis i) f φ hφ h
    change (∫ x,φ x*chartDirectional (endUnitAxis i) f x)=_
    linarith only [Z]
  exact ⟨lp u uc.continuousOn,fun j=>lp (V j) (vc j).continuousOn,
    fun i j=>lp (W i j) (wc i j),
    fun j=>read u ((uc.of_le (by norm_num : (1:WithTop ENat)≤2)).mono ob) j,
    fun i j=>read (V j) ((vc j).mono ob) i⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_classical_C2_supplies_same_local_L2_and_weak_jets