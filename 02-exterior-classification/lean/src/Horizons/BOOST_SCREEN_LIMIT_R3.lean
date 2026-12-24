import HORIZON_RECURRENCE_NESTED_COMPACTS_R2
import DOC_ACTUAL_AF_FIRST_RADIUS

open Filter Function
open scoped Topology
namespace EMClassification

/-- If a positive boost scale escapes, its inverse kills the
longitudinal coordinate. This version proves the numerical
limit directly, so it works for arbitrary divergent subsequences. -/
theorem horizon_reciprocal_boost_tendsto_zero (lam : ℕ → ℝ)
    (hlam : Tendsto lam atTop atTop) :
    Tendsto (fun n => (lam n)⁻¹) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have ht : ∀ᶠ n in atTop, 1/ε + 1 ≤ lam n := tendsto_atTop.1 hlam _
  rw [eventually_atTop] at ht
  obtain ⟨N,hN⟩ := ht
  refine ⟨N,fun n hn => ?_⟩
  have hn' : 1/ε < lam n := lt_of_lt_of_le (lt_add_one _) (hN n hn)
  have hp : 0 < lam n := (div_pos zero_lt_one hε).trans hn'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (inv_nonneg.mpr hp.le),inv_eq_one_div,div_lt_iff₀ hp]
  have hh := (div_lt_iff₀ hε).mp hn'
  simpa only [mul_comm] using hh

/-- Pointwise limit of all four screen-block slots in the true
inverse boost pullback. Continuity is joint in the compressed
longitudinal coordinate and the uncompressed screen coordinates. -/
theorem horizon_boost_screen_slots {E : Type*} [TopologicalSpace E]
    {F : Type*} [TopologicalSpace F]
    (lam : ℕ → ℝ) (hlam : Tendsto lam atTop atTop)
    {x : ℕ → E} {x₀ : E} (hx : Tendsto x atTop (𝓝 x₀))
    (Btt : E × (ℝ × F) → ℝ) (Bti Bit : E × (ℝ × F) → ℝ)
    (Bij : E × (ℝ × F) → ℝ) (k : ℝ) (ξ : F)
    (htt : ContinuousAt Btt (x₀,(0,ξ))) (hti : ContinuousAt Bti (x₀,(0,ξ)))
    (hit : ContinuousAt Bit (x₀,(0,ξ))) (hij : ContinuousAt Bij (x₀,(0,ξ))) :
    let p := fun n => (x n,((lam n)⁻¹*k,ξ))
    Tendsto (fun n => (lam n)⁻¹ * (lam n)⁻¹ * Btt (p n)) atTop (𝓝 0) ∧
    Tendsto (fun n => (lam n)⁻¹ * Bti (p n)) atTop (𝓝 0) ∧
    Tendsto (fun n => (lam n)⁻¹ * Bit (p n)) atTop (𝓝 0) ∧
    Tendsto (fun n => Bij (p n)) atTop (𝓝 (Bij (x₀,(0,ξ)))) := by
  let p := fun n => (x n,((lam n)⁻¹*k,ξ))
  have hInv : Tendsto (fun n => (lam n)⁻¹) atTop (𝓝 (0:ℝ)) :=
    horizon_reciprocal_boost_tendsto_zero lam hlam
  have hk : Tendsto (fun n => (lam n)⁻¹*k) atTop (𝓝 0) := by
    simpa only [zero_mul] using hInv.mul (show Tendsto (fun _ : ℕ => k) atTop (𝓝 k) from tendsto_const_nhds)
  have hp : Tendsto p atTop (𝓝 (x₀,(0,ξ))) := hx.prodMk_nhds (hk.prodMk_nhds tendsto_const_nhds)
  have h₀ := htt.tendsto.comp hp
  have h₁ := hti.tendsto.comp hp
  have h₂ := hit.tendsto.comp hp
  exact ⟨by simpa only [zero_mul,Function.comp_apply] using (hInv.mul hInv).mul h₀,
    by simpa only [zero_mul,Function.comp_apply] using hInv.mul h₁,
    by simpa only [zero_mul,Function.comp_apply] using hInv.mul h₂,hij.tendsto.comp hp⟩

end EMClassification
#print axioms EMClassification.horizon_reciprocal_boost_tendsto_zero
#print axioms EMClassification.horizon_boost_screen_slots
