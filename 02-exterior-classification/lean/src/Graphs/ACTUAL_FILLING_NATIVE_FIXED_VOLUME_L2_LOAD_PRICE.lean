import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_SAME_PHYSICAL_L2_PRICE_R2

/-! The uniform approximation of the original physical load
pays the same fixed-volume L² inverse norm. The factor is
exactly the square root of that original total volume. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology ENNReal
noncomputable section

theorem actualFilling_same_fixed_volume_load_L2_sup_price
    {B : Type*} [MeasurableSpace B] (μ : Measure B) [IsFiniteMeasure μ]
    (f : B→ℝ) (F : MemLp f 2 μ) (C : ℝ) (C₀ : 0≤C) (fB : ∀ x,|f x|≤C) :
    ‖F.toLp f‖≤C*Real.sqrt (μ.real univ) := by
  let P : Lp ℝ 2 μ := F.toLp f
  have eq : (fun x=>inner ℝ (P x) (P x))=ᵐ[μ] (fun x=>(f x)^2) := (MemLp.coeFn_toLp F).mono (fun x hx=>by
    change P x=f x at hx
    change inner ℝ (P x) (P x)=(f x)^2
    rw [hx,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs])
  have e : ‖P‖^2=∫ x,(f x)^2 ∂μ := by
    rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
    exact integral_congr_ae eq
  have S : (∫ x,(f x)^2 ∂μ)≤C^2*μ.real univ := by
    have M := integral_mono ((MeasureTheory.L2.integrable_inner P P).congr eq) (integrable_const (C^2))
      (fun x=>by simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) (fB x) 2))
    rwa [integral_const,smul_eq_mul,mul_comm] at M
  rw [←e] at S
  have q := Real.sqrt_le_sqrt S
  rwa [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul (sq_nonneg C),Real.sqrt_sq C₀] at q

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_same_fixed_volume_load_L2_sup_price