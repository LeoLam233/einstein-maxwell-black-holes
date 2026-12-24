import TOD6_HORIZON_MOSER_ACTUAL_FACTORS_R3
import TOD6_HORIZON_MOSER_MOMENT_LIMIT

open Set Filter MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section

def horizonMoserNatP (j : ℕ) : ℕ := 2*3^j

theorem horizonMoserNatP_atTop : Tendsto horizonMoserNatP atTop atTop := by
  apply tendsto_atTop_mono (f:=fun j : ℕ => j) _ tendsto_id
  intro j
  induction j with
  | zero => norm_num [horizonMoserNatP]
  | succ j ih =>
      unfold horizonMoserNatP at *
      rw [pow_succ]
      have hp : 0 < (3:ℕ)^j := pow_pos (by norm_num) _
      omega

/-- The actual Moser factors and increasing even exponents turn a
single initial square norm bound into an essential bound. The
moment hypothesis permits the approximating balls to be larger than
the final ball, using only the very same scalar test. -/
theorem horizon_moser_iteration_ess_bound
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ) (hf : Measurable f) (h0 : ∀ᵐ x ∂μ, 0 ≤ f x)
    (a : ℕ → ℝ) {C M : ℝ} (hC : 1 ≤ C) (hM : 0 < M)
    (ha : ∀ j, 0 < a j) (ha₀ : a 0 ≤ M)
    (hstep : ∀ j, a (j+1) ≤
      (C*(horizonMoserP j)^4/(horizonMoserGap j)^2) ^ (horizonMoserP j)⁻¹ * a j)
    (hInt : ∀ j, Integrable (fun x => f x^horizonMoserNatP j) μ)
    (hMom : ∀ j, (∫ x, f x^horizonMoserNatP j ∂μ) ≤ (a j)^horizonMoserNatP j) :
    ∃ L > 0, ∀ m > L, μ {x | m ≤ f x} = 0 := by
  obtain ⟨e,hs,he,hRead⟩ := horizon_moser_actual_log_factor hC
  have hS (j : ℕ) : a (j+1) ≤ Real.exp (e j)*a j := by rw [hRead]; exact hstep j
  let L := Real.exp (∑' j, e j)*M
  have hL : 0 < L := mul_pos (Real.exp_pos _) hM
  have hB (j : ℕ) : a j ≤ L :=
    (horizon_moser_discrete_bound a e ha he hs hS j).trans
      (mul_le_mul_of_nonneg_left ha₀ (Real.exp_nonneg _))
  refine ⟨L,hL,?_⟩
  intro m hm
  apply horizon_ess_bound_of_unbounded_moments μ f hf h0 horizonMoserNatP horizonMoserNatP_atTop
    hL hm hInt
  intro j
  exact (hMom j).trans (pow_le_pow_left₀ (ha j).le (hB j) _)

end
end EMClassification
#print axioms EMClassification.horizonMoserNatP_atTop
#print axioms EMClassification.horizon_moser_iteration_ess_bound