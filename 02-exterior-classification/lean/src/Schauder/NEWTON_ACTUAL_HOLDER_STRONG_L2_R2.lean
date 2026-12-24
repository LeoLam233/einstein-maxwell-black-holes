import TOD4_SCHAUDER_NEWTON_ACTUAL_RADIAL_TAIL_STRONG_LIMIT_R2
import TOD4_SCHAUDER_NEWTON_ACTUAL_MOLLIFIED_POINT_LIMIT_R2
import TOD4_SCHAUDER_NEWTON_ACTUAL_COMPENSATED_SUP_R6

/-! Completion on actual Hölder data: each true Hessian slot of
the smooth mollified Newton potential converges strongly in L²
to the same compensated slot. All tails use one support radius. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualNewton_L1_source_on_fixed_support
    (u : SpaceModel→ℝ) (hu : Continuous u) (S B : ℝ) (_hB : 0≤B)
    (hU : ∀ x,|u x|≤B) (hS : tsupport u⊆closedBall (0:SpaceModel) S) :
    (∫ x,|u x|)≤B*((volume : Measure SpaceModel) (closedBall (0:SpaceModel) S)).toReal := by
  let A := closedBall (0:SpaceModel) S
  have r : (∫ x in A,|u x|)=(∫ x,|u x|) := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    exact ae_of_all _ (fun x h=>by rw [image_eq_zero_of_notMem_tsupport (fun p=>h (hS p)),abs_zero])
  rw [←r]
  have J : (∫ _x in A,B)=B*((volume : Measure SpaceModel) A).toReal := by
    rw [setIntegral_const,Measure.real,smul_eq_mul,mul_comm]
  rw [←J]
  exact integral_mono (hu.abs.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)) hU

theorem actualNewton_compactHolder_same_Hessian_strong_L2
    (u : SpaceModel→ℝ) (hu : Continuous u) (α C B S : ℝ)
    (hα : 0<α) (hα₁ : α<1) (hC : 0≤C) (hB : 0≤B) (hS₀ : 0<S)
    (hU : ∀ x,|u x|≤B) (hH : ∀ x y,|u x-u y|≤C*‖x-y‖^α)
    (hS : tsupport u⊆closedBall (0:SpaceModel) S)
    (r : ℕ→ℝ) (hr : ∀ n,0<r n) (hr₁ : ∀ n,r n≤1) (r₀ : Tendsto r atTop (𝓝 0))
    (i j : Ix3) :
    let K := fun n x=>graphCoreHessian (graphNewtonConvolution (actualNewtonSmoothDatum u (r n))) x i j
    let U := fun x=>actualNewtonCompensatedHessian u x i j
    (∀ n,Integrable (fun x=>(K n x-U x)^2) volume) ∧
      Tendsto (fun n=>∫ x,(K n x-U x)^2) atTop (𝓝 0) := by
  intro K U
  let V := fun n=>actualNewtonSmoothDatum u (r n)
  have hV (n : ℕ) := actualNewton_mollifier_true_datum_bounds u hu (r n) S B (hr n) hS hU
  let T := 2*(S+1)
  let I := B*((volume : Measure SpaceModel) (closedBall (0:SpaceModel) (S+1))).toReal
  have hI : 0≤I := mul_nonneg hB ENNReal.toReal_nonneg
  have mV (n : ℕ) : ContDiff ℝ ∞ (V n) := (hV n).1
  have vol (n : ℕ) : tsupport (V n)⊆closedBall (0:SpaceModel) (S+1) :=
    ((hV n).2.2.1).trans (closedBall_subset_closedBall (by linarith only [hr₁ n]))
  have Price (n : ℕ) : (∫ y,|V n y|)≤I :=
    actualNewton_L1_source_on_fixed_support (V n) (mV n).continuous (S+1) B hB (hV n).2.2.2 (vol n)
  have eq (n : ℕ) (x : SpaceModel) : K n x=actualNewtonCompensatedHessian (V n) x i j :=
    actualNewton_convolution_Hessian_same_source (V n) (mV n) (hV n).2.1 x i j
  have pt (x : SpaceModel) : Tendsto (fun n=>K n x) atTop (𝓝 (U x)) :=
    (actualNewton_compensated_mollified_tendsto_same u hu α C B S hα hC hB hU hH hS r hr hr₁ r₀
      x i j).congr' (Eventually.of_forall (fun n=>(eq n x).symm))
  have MK (n : ℕ) : Measurable (K n) :=
    (graphCoreHessian_smooth (graphNewtonConvolution (V n))
      (actualNewton_convolution_smooth (V n) (hV n).2.1 (mV n)) i j).continuous.measurable
  have CU : Continuous U := by
    apply continuous_iff_continuousAt.mpr
    intro y
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let B₀ := actualNewtonHolderSeminormConstant α*C+32*graphNewtonScale*(4*Real.pi)*B
    have N : ContinuousAt (fun z : SpaceModel=>‖z-y‖) y :=
      (continuous_id.sub continuous_const).norm.continuousAt
    have J : Tendsto (fun z : SpaceModel=>B₀*‖z-y‖^α) (𝓝 y) (𝓝 0) := by
      have E := (N.rpow_const (Or.inr hα.le)).tendsto.const_mul B₀
      simpa only [sub_self,norm_zero,Real.zero_rpow hα.ne',mul_zero] using E
    filter_upwards [J (Iio_mem_nhds hε)] with z hz
    have H' := actualNewton_compensated_Hessian_holder u hu S α B C hα hα₁ hB hU hC hH hS
      y (z-y) i j
    rw [show y+(z-y)=z by abel] at H'
    rw [Real.dist_eq,abs_sub_comm]
    exact H'.trans_lt hz
  have MU : Measurable U := CU.measurable
  let S₀ := 4*C*((2:ℝ)^α/α)+4*graphNewtonScale*I+B/3
  let F₀ := 32*graphNewtonScale*I
  have κ : 0≤graphNewtonScale := by unfold graphNewtonScale; positivity
  have s₀ : 0≤S₀ := by dsimp [S₀]; positivity
  have f₀ : 0≤F₀ := by dsimp [F₀]; positivity
  have Sup (n : ℕ) (x : SpaceModel) : |K n x|≤S₀ := by
    rw [eq]
    have h := actualNewton_compensated_Hessian_supremum (V n) (mV n).continuous (hV n).2.1
      α B C hα hB (hV n).2.2.2 hC (actualNewton_mollifier_Holder u hu α C (r n) hH) x i j
    exact h.trans (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (Price n) (by positivity))) le_rfl)
  have Far (n : ℕ) (x : SpaceModel) (hx : T<‖x‖) : |K n x|≤F₀*(‖x‖^3)⁻¹ := by
    have H := (actualNewton_convolution_same_far_two_jets (V n) (mV n) (hV n).2.1 x
      (S+1) (by positivity) hx (vol n)).2.2 i j
    change |K n x|≤_ at H
    refine H.trans ?_
    have E : (‖x‖/2)^3=‖x‖^3/8 := by ring
    rw [E,inv_div]
    refine (mul_le_mul_of_nonneg_left (Price n) (by positivity)).trans_eq ?_
    unfold F₀
    rw [div_eq_mul_inv]
    ring
  exact actualNewton_shared_radial_tail_strong_L2 K U T S₀ F₀ (by dsimp [T]; positivity)
    s₀ f₀ MK MU pt Sup Far

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_L1_source_on_fixed_support
#print axioms EMClassification.Tod4.actualNewton_compactHolder_same_Hessian_strong_L2
