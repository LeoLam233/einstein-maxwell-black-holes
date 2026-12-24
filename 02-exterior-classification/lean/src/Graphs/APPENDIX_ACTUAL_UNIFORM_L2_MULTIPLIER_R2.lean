import TOD4_GRAPH_APPENDIX_ACTUAL_L2_TEST_PAIRING_LIMIT_R3

/-! Strong L² stability under the true uniform variation of a
scalar multiplier on the common chart, used for ∂F evaluated
on mollified versus original jets. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology BigOperators
noncomputable section

theorem actualGraph_uniform_multiplier_strong_L2
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (a f : ℕ→X→ℝ) (A u : X→ℝ)
    (ma : ∀ n,AEStronglyMeasurable (a n) μ) (mA : AEStronglyMeasurable A μ)
    (fI : ∀ n,MemLp (f n) 2 μ) (uI : MemLp u 2 μ)
    (C : ℝ) (hC : 0≤C) (δ : ℕ→ℝ) (hδ : ∀ n,0≤δ n)
    (D : Tendsto δ atTop (𝓝 0))
    (aB : ∀ n,∀ᵐ x ∂μ,|a n x|≤C)
    (aL : ∀ n,∀ᵐ x ∂μ,|a n x-A x|≤δ n)
    (fL : Tendsto (fun n=>∫ x,(f n x-u x)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,(a n x*f n x-A x*u x)^2 ∂μ) atTop (𝓝 0) := by
  have sqI (f : X→ℝ) (h : MemLp f 2 μ) : Integrable (fun x=>f x^2) μ := by
    simpa only [Real.norm_eq_abs,sq_abs] using (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h
  let L := fun n=>2*C^2*(∫ x,(f n x-u x)^2 ∂μ)+2*(δ n)^2*(∫ x,u x^2 ∂μ)
  have L₀ : Tendsto L atTop (𝓝 0) := by
    have h₁ := fL.const_mul (2*C^2)
    have h₂ := ((D.pow 2).const_mul 2).mul_const (∫ x,u x^2 ∂μ)
    simpa [L] using h₁.add h₂
  apply squeeze_zero (fun _=>integral_nonneg (fun _=>sq_nonneg _)) _ L₀
  intro n
  let E := fun x=>(a n x*f n x-A x*u x)^2
  let Q := fun x=>2*C^2*(f n x-u x)^2+2*(δ n)^2*u x^2
  have qI : Integrable Q μ := ((sqI (f n-u) ((fI n).sub uI)).const_mul _).add ((sqI u uI).const_mul _)
  have h : ∀ᵐ x ∂μ,E x≤Q x := by
    filter_upwards [aB n,aL n] with x b d
    have r : a n x*f n x-A x*u x=a n x*(f n x-u x)+(a n x-A x)*u x := by ring
    change (a n x*f n x-A x*u x)^2≤_
    rw [r]
    have y : (a n x)^2≤C^2 := by
      have H := (sq_le_sq₀ (abs_nonneg _) hC).2 b
      rwa [sq_abs] at H
    have z : (a n x-A x)^2≤(δ n)^2 := by
      have H := (sq_le_sq₀ (abs_nonneg _) (hδ n)).2 d
      rwa [sq_abs] at H
    have H := add_le_add (mul_le_mul_of_nonneg_right y (sq_nonneg (f n x-u x)))
      (mul_le_mul_of_nonneg_right z (sq_nonneg (u x)))
    dsimp only [Q]
    nlinarith only [H,sq_nonneg (a n x*(f n x-u x)-(a n x-A x)*u x)]
  have eI : Integrable E μ := qI.mono'
    ((((ma n).mul (fI n).aestronglyMeasurable).sub (mA.mul uI.aestronglyMeasurable)).pow 2)
    (h.mono (fun x H=>by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact H))
  have T := integral_mono_ae eI qI h
  have hQ : (∫ x,Q x ∂μ)=L n := by
    unfold Q L
    let U := fun x=>2*C^2*(f n x-u x)^2
    let V := fun x=>2*(δ n)^2*u x^2
    have iU : Integrable U μ := (sqI (f n-u) ((fI n).sub uI)).const_mul _
    have iV : Integrable V μ := (sqI u uI).const_mul _
    change (∫ x,U x+V x ∂μ)=_
    rw [integral_add iU iV]
    unfold U V
    rw [integral_const_mul,integral_const_mul]
  exact T.trans_eq hQ

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_uniform_multiplier_strong_L2
