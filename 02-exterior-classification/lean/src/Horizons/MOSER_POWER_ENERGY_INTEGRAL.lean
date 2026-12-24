import TOD6_HORIZON_MOSER_POWER_CUTOFF_R2
import TOD6_HORIZON_LOG_CACCIOPPOLI_R4

open Set Filter Function MeasureTheory
namespace EMClassification
noncomputable section
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- Integrated weighted Caccioppoli step in the original Moser
power test. Q is the sum of the actual cutoff and lower-order
terms left after the nonpositive leading D(W^p) term is dropped. -/
theorem horizon_moser_power_energy_integral
    {c M J t C : ℝ} (hc : 0 < c) (hJ : 0 ≤ J)
    (A η Z D Q : X → ℝ)
    (hA : ∀ᵐ x ∂μ, 0 ≤ A x)
    (hZ : Integrable (fun x => A x*η x^2*Z x^2) μ)
    (hη : Integrable (fun x => A x*η x^2) μ)
    (hD : Integrable (fun x => A x*D x^2) μ)
    (hQ : Integrable Q μ)
    (hWeak : c*(∫ x, A x*η x^2*Z x^2 ∂μ) ≤ C*(∫ x, A x*η x^2 ∂μ) + ∫ x, Q x ∂μ)
    (hFlux : ∀ᵐ x ∂μ, Q x ≤ A x*(2*M*η x*Z x*D x+2*J*η x*D x+t*J*η x^2*Z x)) :
    (c/2)*(∫ x, A x*η x^2*Z x^2 ∂μ) ≤
       (C+J+(t*J)^2/c)*(∫ x, A x*η x^2 ∂μ) + (4*M^2/c+J)*(∫ x, A x*D x^2 ∂μ) := by
  let f := fun x => (c/2)*(A x*η x^2*Z x^2)
  let g := fun x => (4*M^2/c+J)*(A x*D x^2)
  let h := fun x => (J+(t*J)^2/c)*(A x*η x^2)
  have hf : Integrable f μ := hZ.const_mul _
  have hg : Integrable g μ := hD.const_mul _
  have hh : Integrable h μ := hη.const_mul _
  have hPt : ∀ᵐ x ∂μ, Q x ≤ (f x+g x)+h x := by
    filter_upwards [hA,hFlux] with x hx hF
    have hY := horizon_moser_power_cutoff_absorb (c:=c) (A:=M) (J:=J) (p:=t)
      (η:=η x) (Z:=Z x) (D:=D x) hc hJ
    have hY' := mul_le_mul_of_nonneg_left hY hx
    apply hF.trans
    exact hY'.trans_eq (by dsimp only [f,g,h]; ring)
  have hI := integral_mono_ae hQ ((hf.add hg).add hh) hPt
  have hEq : (∫ x, (f x+g x)+h x ∂μ) =
      (c/2)*(∫ x, A x*η x^2*Z x^2 ∂μ) +
        (4*M^2/c+J)*(∫ x, A x*D x^2 ∂μ) +
        (J+(t*J)^2/c)*(∫ x, A x*η x^2 ∂μ) := by
    calc
      _ = (∫ x, f x + g x ∂μ) + ∫ x, h x ∂μ := integral_add (hf.add hg) hh
      _ = (∫ x, f x ∂μ)+(∫ x, g x ∂μ)+∫ x, h x ∂μ :=
        congrArg (fun d : ℝ => d+∫ x, h x ∂μ) (integral_add hf hg)
      _ = _ := by dsimp only [f,g,h]; simp only [integral_const_mul]
  have hI' : (∫ x, Q x ∂μ) ≤ _ := hI.trans_eq hEq
  linarith only [hI',hWeak]

end
end EMClassification
#print axioms EMClassification.horizon_moser_power_energy_integral

