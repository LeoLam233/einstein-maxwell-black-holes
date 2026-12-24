import TOD6_HORIZON_MOSER_ACTUAL_POWER_ENERGY_R2
import TOD6_HORIZON_MOSER_TEST_ADMISSIBILITY
import Mathlib.Analysis.Calculus.Rademacher

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section

/-- Supply the true integrability obligations of the tested power
energy from pointwise coefficient bounds, not from an approximation
or a separate graph equation. -/
theorem horizon_moser_actual_power_energy_bounded_data
    (μ : Measure SpaceModel) [IsFiniteMeasure μ]
    (η z : SpaceModel → ℝ) (p : ℕ)
    {Cη Cz CW MW : NNReal}
    (hη : Differentiable ℝ η) (hηLip : LipschitzWith Cη η)
    (hη₀ : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (hz : LipschitzWith Cz z)
    (hW : LipschitzWith CW (fun x => 1+max 0 (z x)))
    (hWb : ∀ x, |1+max 0 (z x)| ≤ MW)
    (hPlus : ∀ᵐ x ∂μ, DifferentiableAt ℝ (fun y => max 0 (z y)) x)
    (AD J : SpaceModel → SpaceModel) (B : SpaceModel → ℝ)
    (hMAd : AEStronglyMeasurable AD μ) (hMJ : AEStronglyMeasurable J μ)
    (hMB : AEStronglyMeasurable B μ) {B₀ : ℝ} (hB₀ : ∀ᵐ x ∂μ, |B x| ≤ B₀)
    {c M J₀ C : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (hJ₀ : 0 ≤ J₀)
    (hCoer : ∀ᵐ x ∂μ, c*‖fderiv ℝ z x‖^2-C ≤ B x)
    (hAcc : ∀ᵐ x ∂μ, 0 ≤ inner ℝ (AD x) (horizonWrittenDualVector (fderiv ℝ z x)) ∧
      ‖AD x‖ ≤ M*‖fderiv ℝ z x‖ ∧ ‖J x‖ ≤ J₀) :
    let W := fun x => 1+max 0 (z x)
    let ψ := fun x => η x^2*W x^p
    let Z := fun x => ‖fderiv ℝ z x‖
    let D := fun x => ‖fderiv ℝ η x‖
    let Q := fun x => -inner ℝ (AD x+J x) (horizonWrittenDualVector (fderiv ℝ ψ x))
    (0 ≤ ∫ x, Q x-ψ x*B x ∂μ) →
    Integrable (fun x => W x^p) μ ∧ Integrable (fun x => W x^p*η x^2) μ ∧
    Integrable (fun x => W x^p*D x^2) μ ∧ Integrable (fun x => W x^p*η x^2*Z x^2) μ ∧
    (c/2)*(∫ x, W x^p*η x^2*Z x^2 ∂μ) ≤
      (C+J₀+((p:ℝ)*J₀)^2/c)*(∫ x, W x^p*η x^2 ∂μ) +
       (4*M^2/c+J₀)*(∫ x, W x^p*D x^2 ∂μ) := by
  dsimp only
  intro hWeak
  let W := fun x => 1+max 0 (z x)
  let ψ := fun x => η x^2*W x^p
  let Z := fun x => ‖fderiv ℝ z x‖
  let D := fun x => ‖fderiv ℝ η x‖
  let Q := fun x => -inner ℝ (AD x+J x) (horizonWrittenDualVector (fderiv ℝ ψ x))
  have hηAbs (x : SpaceModel) : |η x| ≤ (1:NNReal) := by
    rw [abs_of_nonneg (hη₀ x).1]
    exact (hη₀ x).2
  have hW₀ (x : SpaceModel) : 0 ≤ W x := add_nonneg zero_le_one (le_max_left _ _)
  obtain ⟨⟨Cψ,hψ⟩,_,_⟩ := horizon_moser_rough_power_test η W hηLip hW hηAbs hWb hW₀ p
  have hD (x : SpaceModel) : D x ≤ Cη := norm_fderiv_le_of_lipschitz ℝ hηLip
  have hZ (x : SpaceModel) : Z x ≤ Cz := norm_fderiv_le_of_lipschitz ℝ hz
  have hψD (x : SpaceModel) : ‖fderiv ℝ ψ x‖ ≤ Cψ := norm_fderiv_le_of_lipschitz ℝ hψ
  have hDZ : AEStronglyMeasurable Z μ := (measurable_fderiv ℝ z).aestronglyMeasurable.norm
  have hDD : AEStronglyMeasurable D μ := (measurable_fderiv ℝ η).aestronglyMeasurable.norm
  have hU (x : SpaceModel) : |W x^p| ≤ (MW:ℝ)^p := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hWb x) p
  have hSq (x : SpaceModel) : |η x^2| ≤ 1 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hηAbs x) 2).trans_eq (one_pow _)
  have hP (x : SpaceModel) : |W x^p*η x^2| ≤ (MW:ℝ)^p := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hSq x) (abs_nonneg _)).trans (by rw [mul_one]; exact hU x)
  have hMP : AEStronglyMeasurable (fun x => W x^p*η x^2) μ :=
    ((hW.continuous.pow _).mul (hηLip.continuous.pow _)).aestronglyMeasurable
  have hMU : AEStronglyMeasurable (fun x => W x^p) μ := (hW.continuous.pow _).aestronglyMeasurable
  have hInt {f : SpaceModel → ℝ} (hMe : AEStronglyMeasurable f μ) {R : ℝ}
      (hR : ∀ᵐ x ∂μ, |f x| ≤ R) : Integrable f μ :=
    memLp_one_iff_integrable.mp (MemLp.of_bound hMe R (by simpa only [Real.norm_eq_abs] using hR))
  have hIntZ : Integrable (fun x => W x^p*η x^2*Z x^2) μ := by
    refine hInt (hMP.mul (hDZ.pow _)) (R:=(MW:ℝ)^p*(Cz:ℝ)^2) (Eventually.of_forall ?_)
    intro x
    rw [abs_mul,abs_of_nonneg (sq_nonneg (Z x))]
    exact mul_le_mul (hP x) (pow_le_pow_left₀ (norm_nonneg _) (hZ x) _) (sq_nonneg _) (by positivity)
  have hIntD : Integrable (fun x => W x^p*D x^2) μ := by
    refine hInt (hMU.mul (hDD.pow _)) (R:=(MW:ℝ)^p*(Cη:ℝ)^2) (Eventually.of_forall ?_)
    intro x
    rw [abs_mul,abs_of_nonneg (sq_nonneg (D x))]
    exact mul_le_mul (hU x) (pow_le_pow_left₀ (norm_nonneg _) (hD x) _) (sq_nonneg _) (by positivity)
  have hIntB : Integrable (fun x => W x^p*η x^2*B x) μ := by
    refine hInt (hMP.mul hMB) (R:=(MW:ℝ)^p*B₀) ?_
    filter_upwards [hB₀] with x hx
    rw [abs_mul]
    exact mul_le_mul (hP x) hx (abs_nonneg _) (by positivity)
  have hMD : AEStronglyMeasurable (fun x => horizonWrittenDualVector (fderiv ℝ ψ x)) μ := by
    have hMap : Continuous horizonWrittenDualVector := by
      apply (LipschitzWith.of_dist_le_mul (K:=(1:NNReal)) ?_).continuous
      intro x y
      have hSub : horizonWrittenDualVector (x-y) = horizonWrittenDualVector x-horizonWrittenDualVector y := by
        ext i
        rfl
      rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,← hSub,horizon_written_dual_vector_norm]
    exact (hMap.measurable.comp (measurable_fderiv ℝ ψ)).aestronglyMeasurable
  have hMQ : AEStronglyMeasurable Q μ :=
    (continuous_inner.comp_aestronglyMeasurable ((hMAd.add hMJ).prodMk hMD)).neg
  have hIntQ : Integrable Q μ := by
    refine hInt hMQ (R:=(M*Cz+J₀)*Cψ) ?_
    filter_upwards [hAcc] with x hx
    rw [show Q x = _ from rfl,abs_neg]
    have hF : ‖AD x+J x‖ ≤ M*Cz+J₀ :=
      (norm_add_le _ _).trans (add_le_add (hx.2.1.trans (mul_le_mul_of_nonneg_left (hZ x) hM)) hx.2.2)
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hF (by
      rw [horizon_written_dual_vector_norm]; exact hψD x) (norm_nonneg _) (by positivity))
  have hCut := hInt hMP (Eventually.of_forall hP)
  refine ⟨hInt hMU (Eventually.of_forall hU), hCut, hIntD, hIntZ, ?_⟩
  exact horizon_moser_actual_power_energy μ η z p hη hz.continuous (fun x => (hη₀ x).1)
    hPlus AD J B hc hJ₀ hCoer hAcc hIntZ hCut hIntD hIntQ hIntB hWeak

end
end EMClassification
#print axioms EMClassification.horizon_moser_actual_power_energy_bounded_data