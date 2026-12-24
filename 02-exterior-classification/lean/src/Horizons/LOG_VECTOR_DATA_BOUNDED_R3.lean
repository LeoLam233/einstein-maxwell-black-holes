import TOD6_HORIZON_MOSER_ACTUAL_LOG_VECTOR_BOUNDS_R3
import TOD6_HORIZON_LOCAL_LIPSCHITZ_GAP_EXTENSION_R2
import Mathlib.Analysis.Calculus.Rademacher

open Set Filter Function MeasureTheory
open scoped Topology BigOperators RealInnerProductSpace
namespace EMClassification
noncomputable section

theorem horizon_log_shift_and_weight_are_admissible
    (v : SpaceModel → ℝ) {Cv : NNReal} (hv : LipschitzWith Cv v)
    {V m τ : ℝ} (hV : ∀ x, v x ∈ Icc 0 V) (hm : 0 < m) (hτ : 0 < τ) :
    let z := fun x => Real.log ((m+τ)/(v x+τ))
    ∃ Cz CW MW : NNReal, LipschitzWith Cz z ∧
      LipschitzWith CW (fun x => 1+max 0 (z x)) ∧
      ∀ x, |1+max 0 (z x)| ≤ MW := by
  dsimp only
  let τ' : NNReal := ⟨τ,hτ.le⟩
  let Cz : NNReal := τ'⁻¹*Cv
  let z := fun x => Real.log ((m+τ)/(v x+τ))
  have hEq (x : SpaceModel) : z x = Real.log (m+τ)-Real.log (v x+τ) :=
    Real.log_div (add_pos hm hτ).ne' (add_pos_of_nonneg_of_pos (hV x).1 hτ).ne'
  have hZ : LipschitzWith Cz z := by
    rw [funext hEq]
    exact horizon_log_shift_lipschitz v hv (fun x => (hV x).1) m τ' (show 0 < τ' from hτ)
  let M := 1+max 0 (Real.log (m+τ)-Real.log τ)
  have hM : 0 ≤ M := add_nonneg zero_le_one (le_max_left _ _)
  refine ⟨Cz,Cz,⟨M,hM⟩,hZ,horizon_positive_part_weight_lipschitz z hZ,?_⟩
  intro x
  change |1+max 0 (z x)| ≤ M
  rw [abs_of_nonneg (add_nonneg zero_le_one (le_max_left _ _)),hEq]
  apply add_le_add_right
  apply max_le_max le_rfl
  exact sub_le_sub_left (Real.log_le_log hτ (le_add_of_nonneg_left (hV x).1)) _

theorem horizon_log_vector_data_aebounded
    (μ : Measure SpaceModel) (A : SpaceModel → Fin 3 → Fin 3 → ℝ)
    (b c : SpaceModel → Fin 3 → ℝ) (d v : SpaceModel → ℝ)
    (hV : ∀ x, 0 ≤ v x) {m τ c₀ M J₀ J₁ D₀ : ℝ}
    (hm : 0 < m) (hτ : 0 < τ) (hc : 0 < c₀) (hM : 0 ≤ M)
    (hJ : 0 ≤ J₀) (hJ₁ : 0 ≤ J₁) (_hD : 0 ≤ D₀)
    (hDiff : ∀ᵐ x ∂μ, DifferentiableAt ℝ v x)
    (hAb : ∀ᵐ x ∂μ, ∀ i j, |A x i j| ≤ M)
    (hBb : ∀ᵐ x ∂μ, ∀ i, |b x i| ≤ J₀)
    (hCb : ∀ᵐ x ∂μ, ∀ i, |c x i| ≤ J₁)
    (hDb : ∀ᵐ x ∂μ, |d x| ≤ D₀)
    (hEll : ∀ᵐ x ∂μ, ∀ a : SpaceModel, c₀*‖a‖^2 ≤
      ∑ i : Fin 3, (∑ j : Fin 3, A x i j*a j)*a i) :
    let z := fun x => Real.log ((m+τ)/(v x+τ))
    let AD := fun x => horizonWrittenAD (A x) (fderiv ℝ z x)
    let J := fun x => horizonWrittenJ (b x) (v x) τ
    let B := fun x => (∑ i, ((AD x+J x) i+c x i)*fderiv ℝ z x (horizonWrittenBasis i))-
      d x*v x/(v x+τ)
    let E := 3*(J₀+J₁)^2/(2*c₀)+D₀
    (∀ᵐ x ∂μ, (c₀/2)*‖fderiv ℝ z x‖^2-E ≤ B x) ∧
    (∀ᵐ x ∂μ, 0 ≤ inner ℝ (AD x) (horizonWrittenDualVector (fderiv ℝ z x)) ∧
      ‖AD x‖ ≤ (9*M)*‖fderiv ℝ z x‖ ∧ ‖J x‖ ≤ 3*J₀) ∧
    (∀ {Cz : NNReal}, LipschitzWith Cz z → ∃ B₀ : ℝ, ∀ᵐ x ∂μ, |B x| ≤ B₀) := by
  dsimp only
  let z := fun x => Real.log ((m+τ)/(v x+τ))
  let AD := fun x => horizonWrittenAD (A x) (fderiv ℝ z x)
  let J := fun x => horizonWrittenJ (b x) (v x) τ
  have hBoth := hDiff.and (hEll.and (hBb.and (hCb.and hDb)))
  have hCore : ∀ᵐ x ∂μ, _ := hBoth.mono (fun x hx =>
    horizon_written_actual_log_coercive_vectors (A x) (b x) (c x) (d x) v
      hx.1 (hV x) hτ hm hc hJ hJ₁ hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2 hx.2.1)
  have hAJ : ∀ᵐ x ∂μ, ‖AD x‖ ≤ 9*M*‖fderiv ℝ z x‖ ∧ ‖J x‖ ≤ 3*J₀ := by
    filter_upwards [hAb,hBb] with x ha hb
    exact ⟨horizon_written_actual_A_operator_bound (A x) (fderiv ℝ z x) hM ha,
      horizon_written_log_J_norm_bound (b x) (hV x) hτ hJ hb⟩
  refine ⟨hCore.mono (fun _ hx => hx.2),?_,?_⟩
  · filter_upwards [hCore,hAJ] with x hx h
    exact ⟨hx.1,h⟩
  · intro Cz hz
    refine ⟨3*(9*M*Cz+3*J₀+J₁)*Cz+D₀,?_⟩
    filter_upwards [hAJ,hCb,hDb] with x h hcX hdX
    have hDz : ‖fderiv ℝ z x‖ ≤ Cz := norm_fderiv_le_of_lipschitz ℝ hz
    have hDi (i : Fin 3) : |fderiv ℝ z x (horizonWrittenBasis i)| ≤ Cz := by
      rw [← Real.norm_eq_abs]
      have hBi : ‖horizonWrittenBasis i‖ = 1 :=
        (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one i
      simpa only [hBi,mul_one] using (fderiv ℝ z x).le_opNorm (horizonWrittenBasis i) |>.trans
        (mul_le_mul_of_nonneg_right hDz (norm_nonneg _))
    have hPC (i : Fin 3) : |(AD x+J x) i+c x i| ≤ 9*M*Cz+3*J₀+J₁ := by
      calc
        _ ≤ |(AD x+J x) i|+|c x i| := abs_add_le _ _
        _ ≤ (‖AD x‖+‖J x‖)+J₁ := by
          apply add_le_add _ (hcX i)
          rw [← Real.norm_eq_abs]
          exact (PiLp.norm_apply_le (AD x+J x) i).trans (norm_add_le _ _)
        _ ≤ _ := add_le_add_left (add_le_add (h.1.trans
          (mul_le_mul_of_nonneg_left hDz (by positivity))) h.2) _
    have hVτ : 0 ≤ v x/(v x+τ) := div_nonneg (hV x) (add_pos_of_nonneg_of_pos (hV x) hτ).le
    have hV1 : v x/(v x+τ) ≤ 1 :=
      (div_le_one (add_pos_of_nonneg_of_pos (hV x) hτ)).mpr (le_add_of_nonneg_right hτ.le)
    have hSrc : |d x*v x/(v x+τ)| ≤ D₀ := by
      rw [mul_div_assoc,abs_mul,abs_of_nonneg hVτ]
      exact (mul_le_of_le_one_right (abs_nonneg _) hV1).trans hdX
    apply (abs_sub _ _).trans
    apply add_le_add _ hSrc
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ∑ i : Fin 3, ‖((AD x+J x) i+c x i)*fderiv ℝ z x (horizonWrittenBasis i)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin 3, (9*M*Cz+3*J₀+J₁)*Cz := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
        exact mul_le_mul (hPC i) (hDi i) (abs_nonneg _) (by positivity)
      _ = _ := by simp only [Fin.sum_univ_three]; ring

end
end EMClassification
#print axioms EMClassification.horizon_log_shift_and_weight_are_admissible
#print axioms EMClassification.horizon_log_vector_data_aebounded
