import TOD4_GRAPH_APPENDIX_ACTUAL_UNIFORMON_MULTIPLIER

/-! On the actual compact restriction, uniform coefficient
convergence gives strong L² for undifferentiated terms. This
also pays the vertical coefficient times the true first slot. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section

theorem actualGraph_finite_restricted_uniformOn_strongL2
    {X : Type*} [MeasurableSpace X] {μ : Measure X} (S : Set X) (hS : MeasurableSet S)
    (fin : μ S<⊤) (a : ℕ→X→ℝ) (A : X→ℝ)
    (ma : ∀ n,AEStronglyMeasurable (a n) (μ.restrict S))
    (mA : AEStronglyMeasurable A (μ.restrict S))
    (C : ℝ) (hC : 0≤C) (U : TendstoUniformlyOn a A atTop S)
    (ab : ∀ n x,x∈S→|a n x|≤C) (Ab : ∀ x∈S,|A x|≤C) :
    Tendsto (fun n=>∫ x in S,(a n x-A x)^2 ∂μ) atTop (𝓝 0) := by
  let ν := μ.restrict S
  have hν : ν univ<⊤ := by simpa [ν] using fin
  let _ : IsFiniteMeasure ν := ⟨hν⟩
  obtain ⟨δ,hδ,D,H⟩ := actualGraph_uniformOn_error_of_bounded_scalar_fields a A S C hC U ab Ab
  have L := (D.pow 2).mul_const ((ν univ).toReal)
  rw [zero_pow (by decide : (2:ℕ)≠0),zero_mul] at L
  apply squeeze_zero (fun _=>integral_nonneg (fun _=>sq_nonneg _)) _ L
  intro n
  let V := fun x=>(a n x-A x)^2
  have B : ∀ᵐ x ∂ν,V x≤(δ n)^2 := (ae_restrict_mem hS).mono (fun x hx=>by
    simpa only [V,sq_abs] using (sq_le_sq₀ (abs_nonneg _) (hδ n)).2 (H n x hx))
  have J : Integrable V ν := (integrable_const ((δ n)^2)).mono'
    (((ma n).sub mA).pow 2) (B.mono (fun x h=>by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h))
  have E := integral_mono_ae J (integrable_const ((δ n)^2)) B
  rw [integral_const,Measure.real,smul_eq_mul,mul_comm] at E
  exact E

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_finite_restricted_uniformOn_strongL2
