import TOD6_HORIZON_ROUGH_POINCARE_SAME_CUBE_R3
import TOD6_HORIZON_MOSER_INITIAL_SQUARE
import TOD6_HORIZON_MOSER_POSPART_DERIV_R2
import TOD6_HORIZON_LOG_LIPSCHITZ_WEIGHT
import TOD6_HORIZON_COMPACT_LIPSCHITZ_FDERIV_MEMLP_R3

open Set Filter Function MeasureTheory
open scoped Topology BigOperators ENNReal
namespace EMClassification
open Tod3.SpinCompactness
noncomputable section

/-- True initial Moser square moment on the original Euclidean cube.
The log-gradient energy controls the positive-part variance, while
a positive-volume real zero set fixes the mean. -/
theorem horizon_moser_actual_cube_initial_square
    (a c e h : ℝ) (hh : 0 < h) (z : SpaceModel → ℝ) {C D : NNReal}
    (hz : LipschitzWith C z) (hPlus : LipschitzWith D (fun x => max 0 (z x)))
    {B σ E : ℝ} (hB : 0 ≤ B) (hzB : ∀ x, |z x| ≤ B) (hσ : 0 < σ)
    (Q : Set SpaceModel) :
    let K := actualSpaceCubeEquiv ⁻¹' cubeCell a c e h
    let μ := (volume : Measure SpaceModel).restrict K
    σ*(μ univ).toReal ≤ (μ Q).toReal →
    (∀ᵐ x ∂(μ.restrict Q), z x ≤ 0) →
    (∫ x, ‖fderiv ℝ z x‖^2 ∂μ) ≤ E →
    (∫ x, (1+max 0 (z x))^2 ∂μ) ≤
      2*(μ univ).toReal + 2*(2+2/σ)*((3/2)*h^2*
        (∑ i : Fin 3, ‖horizonCubeAxis i‖^2))*E := by
  dsimp only
  intro hQ hZ hE
  let K := actualSpaceCubeEquiv ⁻¹' cubeCell a c e h
  let μ := (volume : Measure SpaceModel).restrict K
  let u := fun x => max 0 (z x)
  let W := fun x => 1+u x
  let m := h⁻¹^3*(∫ x, u x ∂μ)
  have hK : μ univ = (ENNReal.ofReal h)^3 := (horizon_physical_cube_volume_and_mean_bound a c e h hh).1
  let : IsFiniteMeasure μ := ⟨by rw [hK]; finiteness⟩
  have hU₀ (x : SpaceModel) : 0 ≤ u x := le_max_left _ _
  have hU (x : SpaceModel) : |u x| ≤ B := by
    rw [abs_of_nonneg (hU₀ x)]
    exact max_le hB ((le_abs_self (z x)).trans (hzB x))
  have hUI : Integrable (fun x => u x^2) μ := by
    apply memLp_one_iff_integrable.mp
    exact MemLp.of_bound (hPlus.continuous.pow 2).aestronglyMeasurable (B^2)
      (Eventually.of_forall (fun x => by rw [Real.norm_eq_abs,abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hU _) _))
  have hVarI : Integrable (fun x => (u x-m)^2) μ := by
    apply memLp_one_iff_integrable.mp
    have hMe : AEStronglyMeasurable (fun x => (u x-m)^2) μ :=
      ((hPlus.continuous.sub (show Continuous (fun _ : SpaceModel => m) from continuous_const)).pow 2).aestronglyMeasurable
    refine MemLp.of_bound hMe ((B+|m|)^2) (Eventually.of_forall ?_)
    intro x
    change ‖(u x-m)^2‖ ≤ (B+|m|)^2
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hU x) le_rfl)) _
  have hWI : Integrable (fun x => W x^2) μ := by
    apply memLp_one_iff_integrable.mp
    exact MemLp.of_bound ((continuous_const.add hPlus.continuous).pow 2).aestronglyMeasurable ((1+B)^2)
      (Eventually.of_forall (fun x => by
        rw [Real.norm_eq_abs,abs_pow]
        apply pow_le_pow_left₀ (abs_nonneg _)
        exact (abs_add_le _ _).trans (by simpa only [abs_one] using add_le_add le_rfl (hU x))))
  have hZer : ∀ᵐ x ∂(μ.restrict Q), u x = 0 := hZ.mono (fun x hx => max_eq_left hx)
  have hM := horizon_moser_initial_square_bound μ z m σ hσ hQ hZer hUI hVarI hWI
  have hV := horizon_rough_poincare_same_physical_cube a c e h hh u D hPlus hB hU
  have hMeas := (measurable_fderiv ℝ z).aestronglyMeasurable (μ:=μ)
  have hDI : Integrable (fun x => ‖fderiv ℝ z x‖^2) μ := by
    apply memLp_one_iff_integrable.mp
    exact MemLp.of_bound (hMeas.norm.pow 2) ((C:ℝ)^2) (Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hz) _))
  have hI (i : Fin 3) :
      (∫ x, (fderiv ℝ u x (horizonCubeAxis i))^2 ∂μ) ≤
        ‖horizonCubeAxis i‖^2 * (∫ x, ‖fderiv ℝ z x‖^2 ∂μ) := by
    have hDu : AEStronglyMeasurable (fun x => fderiv ℝ u x (horizonCubeAxis i)) μ :=
      (measurable_fderiv_apply_const ℝ u _).aestronglyMeasurable
    have hA : Integrable (fun x => (fderiv ℝ u x (horizonCubeAxis i))^2) μ := by
      apply memLp_one_iff_integrable.mp
      exact MemLp.of_bound (hDu.pow 2) (((D:ℝ)*‖horizonCubeAxis i‖)^2)
        (Eventually.of_forall (fun x => by
          rw [Real.norm_eq_abs,abs_pow,← Real.norm_eq_abs]
          exact pow_le_pow_left₀ (norm_nonneg _) (((fderiv ℝ u x).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hPlus) (norm_nonneg _))) _))
    have hPt : ∀ᵐ x ∂μ, (fderiv ℝ u x (horizonCubeAxis i))^2 ≤
        ‖horizonCubeAxis i‖^2*‖fderiv ℝ z x‖^2 := by
      filter_upwards [ae_restrict_of_ae (s:=K) (hPlus.ae_differentiableAt (μ:=(volume : Measure SpaceModel)))] with x hx
      rw [show fderiv ℝ u x = _ from horizon_moser_pospart_fderiv hz.continuous.continuousAt hx]
      split
      · rw [← sq_abs,← Real.norm_eq_abs,← mul_pow,mul_comm]
        exact pow_le_pow_left₀ (norm_nonneg _) ((fderiv ℝ z x).le_opNorm _) _
      · simp only [zero_apply,zero_pow (n:=2) (by decide)]
        positivity
    exact (integral_mono_ae hA (hDI.const_mul _) hPt).trans_eq (integral_const_mul _ _)
  have hGrad := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hI i)
  rw [← Finset.sum_mul] at hGrad
  have hG : ∑ i : Fin 3, ∫ x, (fderiv ℝ u x (horizonCubeAxis i))^2 ∂μ ≤
      (∑ i : Fin 3, ‖horizonCubeAxis i‖^2)*E :=
    hGrad.trans (mul_le_mul_of_nonneg_left hE (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have hV' := hV.trans (mul_le_mul_of_nonneg_left hG (by positivity))
  have hL : 0 ≤ 2*(2+2/σ) := by positivity
  have hM' := hM.trans (add_le_add (le_refl (2*(μ univ).toReal)) (mul_le_mul_of_nonneg_left hV' hL))
  exact hM'.trans_eq (by ring)

end
end EMClassification
#print axioms EMClassification.horizon_moser_actual_cube_initial_square