import integration_tod3.RestActualAtlasLapseEnergy

/-! The two measured inner-end cutoff prices. On fixed cylindrical
bands the actual small lapse pays the price. On a compact face the
true support is O(ε) in volume; N=O(ε) pays the O(ε⁻¹) cutoff
gradient even without a pointwise derivative trace of N. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function MeasureTheory
open scoped Topology BigOperators ENNReal
noncomputable section
set_option autoImplicit false

theorem rest_mass_actual_inner_cutoff_budget_from_volume_and_uniform_price
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (N g : Y→ℝ) (S : Set Y) (Sm : MeasurableSet S) (Sf : μ S≠∞)
    (d D : ℝ)
    (NI : Integrable (fun x=>N x^2*g x) μ)
    (g0 : ∀ x,0≤g x) (outside : ∀ x∉S,g x=0)
    (nS : ∀ x∈S,|N x|≤d) (gS : ∀ x∈S,g x≤D) :
    0≤(∫ x,N x^2*g x ∂μ) ∧
      (∫ x,N x^2*g x ∂μ)≤(μ S).toReal*(d^2*D) := by
  let h := fun x=>N x^2*g x
  let B := d^2*D
  have T (x : Y) : h x≤S.indicator (fun _=>B) x := by
    by_cases hx : x∈S
    · rw [Set.indicator_of_mem hx]
      have q : N x^2≤d^2 := by
        rw [←sq_abs (N x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (nS x hx) 2
      exact mul_le_mul q (gS x hx) (g0 x) (sq_nonneg d)
    · rw [Set.indicator_of_notMem hx]
      change N x^2*g x≤0
      rw [outside x hx,mul_zero]
  have BI : Integrable (S.indicator (fun _ : Y=>B)) μ :=
    (integrable_indicator_iff Sm).mpr (integrableOn_const Sf)
  have H := integral_mono NI BI T
  rw [integral_indicator Sm,integral_const] at H
  exact ⟨integral_nonneg (fun x=>mul_nonneg (sq_nonneg _) (g0 x)),by simpa [B,Measure.real] using H⟩

theorem rest_mass_actual_cylindrical_cutoff_energy_price_tends_zero
    (p d : ℕ→ℝ) (M D : ℝ)
    (d0 : Tendsto d atTop (𝓝 0))
    (P : ∀ n,0≤p n ∧ p n≤M*(d n^2*D)) : Tendsto p atTop (𝓝 0) := by
  have S : Tendsto (fun n=>M*(d n^2*D)) atTop (𝓝 0) := by
    have H := ((d0.pow 2).mul_const D).const_mul M
    simpa only [zero_pow (by omega : 2≠0),zero_mul,mul_zero] using H
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds S
    (fun n=>(P n).1) (fun n=>(P n).2)

theorem rest_mass_actual_compact_face_cutoff_energy_price_tends_zero
    (p ε : ℕ→ℝ) (C K D : ℝ) (pos : ∀ n,0<ε n)
    (E : Tendsto ε atTop (𝓝 0)) :
    (∀ n,0≤p n ∧ p n≤(C*ε n)*((K*ε n)^2*(D/(ε n)^2))) →
      Tendsto p atTop (𝓝 0) := by
  intro P
  have S : Tendsto (fun n=>C*K^2*D*ε n) atTop (𝓝 0) := by
    simpa only [mul_zero] using E.const_mul (C*K^2*D)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds S
    (fun n=>(P n).1) (fun n=>?_ )
  have R : (C*ε n)*((K*ε n)^2*(D/(ε n)^2))=C*K^2*D*ε n := by
    field_simp [(pos n).ne']
  exact (P n).2.trans_eq R

#print axioms rest_mass_actual_inner_cutoff_budget_from_volume_and_uniform_price
#print axioms rest_mass_actual_cylindrical_cutoff_energy_price_tends_zero
#print axioms rest_mass_actual_compact_face_cutoff_energy_price_tends_zero
end
end EMClassification.Tod3.RestHarmonic
