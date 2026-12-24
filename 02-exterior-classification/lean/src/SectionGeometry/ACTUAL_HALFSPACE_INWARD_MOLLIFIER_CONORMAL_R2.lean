import TOD6_HORIZON_MOLLIFY_FDERIV_R4
import TOD4_GRAPH_ACTUAL_FILLING_MOLLIFIER_CHART_SUPPORT_R3
import TOD2_WEDGE_TEMPORAL_PERTURBATION_ACTUAL_CONORMAL_R3

/-! C30R prop:cut. At a true smooth one-sided visible base,
use twice the kernel radius of inward translation. All points
sampled by the Euclidean mollifier lie strictly on that original
side, including when the test point itself is at the edge. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators
noncomputable section

def actualS1InwardCenter (k : Ix3) (ε : ℝ) (x : SpaceModel) : SpaceModel :=
  x+(2*ε) • endUnitAxis k

theorem actualS1_actual_inward_kernel_samples_open_halfspace
    (k : Ix3) (ε : ℝ) (_E : 0<ε) (x y : SpaceModel) (X : 0≤x k) (Y : ‖y‖≤ε) :
    ε≤(actualS1InwardCenter k ε x-y) k := by
  have A : (endUnitAxis k) k=1 := by simp [endUnitAxis]
  have B : y k≤ε := by
    have W : ‖y k‖≤‖y‖ := PiLp.norm_apply_le y k
    rw [Real.norm_eq_abs] at W
    exact (le_abs_self _).trans (W.trans Y)
  change ε≤x k+(2*ε)*(endUnitAxis k) k-y k
  rw [A,mul_one]
  linarith only [X,B]

def actualS1InwardMollifiedHeight
    (u κ : SpaceModel→ℝ) (k : Ix3) (ε : ℝ) (x : SpaceModel) : ℝ :=
  ∫ y : SpaceModel,κ y*u (actualS1InwardCenter k ε x-y)

theorem actualS1_same_inward_mollifier_has_actual_conormal_average
    (u κ : SpaceModel→ℝ) (k : Ix3) (ε : ℝ) {L : NNReal}
    (Lip : LipschitzWith L u) (K : Integrable κ) (x : SpaceModel)
    (M : ℝ) (bound : ∀ y,|u y|≤M)
    (AE : ∀ᵐ y ∂(volume : Measure SpaceModel),
      DifferentiableAt ℝ u (actualS1InwardCenter k ε x-y))
    (AEM : AEStronglyMeasurable
      (fun y=> κ y • fderiv ℝ u (actualS1InwardCenter k ε x-y)) volume) :
    HasFDerivAt (actualS1InwardMollifiedHeight u κ k ε)
      (∫ y,κ y • fderiv ℝ u (actualS1InwardCenter k ε x-y)) x := by
  let c := actualS1InwardCenter k ε x
  have H := horizon_mollify_fderiv u κ Lip K c bound AE AEM
  have A : HasFDerivAt (actualS1InwardCenter k ε) (ContinuousLinearMap.id ℝ SpaceModel) x := by
    exact (hasFDerivAt_id x).add_const ((2*ε) • endUnitAxis k)
  exact (H.comp x A).congr_fderiv (ContinuousLinearMap.comp_id _)

theorem actualS1_same_frozen_conormal_average_keeps_strict_direction
    (u κ : SpaceModel→ℝ) (k : Ix3) (ε : ℝ) (x v : SpaceModel)
    (t c : ℝ) (mass : (∫ y : SpaceModel,κ y)=1)
    (K : Integrable κ) (pos : ∀ y,0≤κ y)
    (I : Integrable (fun y : SpaceModel=>κ y • fderiv ℝ u (actualS1InwardCenter k ε x-y)))
    (D : HasFDerivAt (actualS1InwardMollifiedHeight u κ k ε)
      (∫ y,κ y • fderiv ℝ u (actualS1InwardCenter k ε x-y)) x)
    (margin : ∀ᵐ y ∂(volume : Measure SpaceModel),κ y≠0→
      c≤t-fderiv ℝ u (actualS1InwardCenter k ε x-y) v) :
    c≤t-fderiv ℝ (actualS1InwardMollifiedHeight u κ k ε) x v := by
  let L := ContinuousLinearMap.apply ℝ ℝ v
  let J := fun y : SpaceModel=>κ y • fderiv ℝ u (actualS1InwardCenter k ε x-y)
  have ev : (∫ y,J y) v=∫ y,(J y) v := (L.integral_comp_comm I).symm
  have IX : Integrable (fun y : SpaceModel => κ y*fderiv ℝ u (actualS1InwardCenter k ε x-y) v) := by
    exact L.integrable_comp I
  have h : ∀ᵐ y ∂(volume : Measure SpaceModel),c*κ y≤
      t*κ y-(κ y*fderiv ℝ u (actualS1InwardCenter k ε x-y) v) := by
    filter_upwards [margin] with y Y
    by_cases E : κ y=0
    · simp [E]
    · nlinarith only [mul_le_mul_of_nonneg_right (Y E) (pos y)]
  have R := integral_mono_ae (K.const_mul c) ((K.const_mul t).sub IX) h
  change (∫ y : SpaceModel,c*κ y) ≤
    (∫ y : SpaceModel,t*κ y-κ y*fderiv ℝ u (actualS1InwardCenter k ε x-y) v) at R
  rw [integral_sub (K.const_mul t) IX,integral_const_mul,integral_const_mul,mass,mul_one,mul_one] at R
  rw [D.fderiv,ev]
  simpa only [J,_root_.smul_apply,smul_eq_mul] using R

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualS1_actual_inward_kernel_samples_open_halfspace
#print axioms EMClassification.Tod4.actualS1_same_inward_mollifier_has_actual_conormal_average
#print axioms EMClassification.Tod4.actualS1_same_frozen_conormal_average_keeps_strict_direction
