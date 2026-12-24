import TOD6_HORIZON_MOSER_YOUNG_R4
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Set Filter
namespace EMClassification
noncomputable section
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- Squared-cutoff logarithmic energy estimate on the chosen ball.
Here Q is the full flux derivative applied to the cutoff, including
the drift, and Z is the actual length of the logarithmic gradient. -/
theorem horizon_log_caccioppoli
    {c M C J0 : ℝ} (hc : 0 < c) (_hJ0 : 0 ≤ J0)
    (η Z D J Q : X → ℝ)
    (hZ : Integrable (fun x => η x ^ 2 * Z x ^ 2) μ)
    (hη : Integrable (fun x => η x ^ 2) μ)
    (hD : Integrable (fun x => D x ^ 2) μ)
    (hQ : Integrable Q μ)
    (hWeak : c * (∫ x, η x ^ 2 * Z x ^ 2 ∂μ) ≤
      C * (∫ x, η x ^ 2 ∂μ) + ∫ x, Q x ∂μ)
    (hFlux : ∀ᵐ x ∂μ, Q x ≤ 2*M*η x*Z x*D x + 2*J x*η x*D x)
    (hDrift : ∀ᵐ x ∂μ, |J x| ≤ J0) :
    (c/2) * (∫ x, η x ^ 2 * Z x ^ 2 ∂μ) ≤
      (C+J0) * (∫ x, η x ^ 2 ∂μ) +
        (2*M^2/c+J0) * (∫ x, D x ^ 2 ∂μ) := by
  let G := fun x => (c/2)*(η x^2*Z x^2) + (2*M^2/c+J0)*D x^2 + J0*η x^2
  have hG : Integrable G μ :=
    ((hZ.const_mul (c/2)).add (hD.const_mul (2*M^2/c+J0))).add (hη.const_mul J0)
  have hLE : ∀ᵐ x ∂μ, Q x ≤ G x := by
    filter_upwards [hFlux,hDrift] with x hF hJ
    have h₁ := horizon_moser_cutoff_absorb (M:=M) (J:=J x)
      (η:=η x) (Z:=Z x) (D:=D x) hc
    have h₂ := mul_le_mul_of_nonneg_right (add_le_add_left hJ (2*M^2/c)) (sq_nonneg (D x))
    have h₃ := mul_le_mul_of_nonneg_right hJ (sq_nonneg (η x))
    dsimp only [G]
    linarith only [hF,h₁,h₂,h₃]
  have hBound := integral_mono_ae hQ hG hLE
  have hGE : (∫ x, G x ∂μ) =
      (c/2) * (∫ x, η x ^ 2 * Z x ^ 2 ∂μ) +
      (2*M^2/c+J0) * (∫ x, D x ^ 2 ∂μ) + J0 * (∫ x, η x ^ 2 ∂μ) := by
    let f := fun x => (c/2)*(η x^2*Z x^2)
    let g := fun x => (2*M^2/c+J0)*D x^2
    let h := fun x => J0*η x^2
    have hf : Integrable f μ := hZ.const_mul _
    have hg : Integrable g μ := hD.const_mul _
    have hh : Integrable h μ := hη.const_mul _
    have h₁ := integral_add (hf.add hg) hh
    have h₂ := integral_add hf hg
    have h₃ : (∫ x, G x ∂μ) = (∫ x, f x ∂μ) + (∫ x, g x ∂μ) + (∫ x, h x ∂μ) := by
      change (∫ x, (f x+g x)+h x ∂μ) = _
      calc
        _ = (∫ x, f x+g x ∂μ) + (∫ x, h x ∂μ) := h₁
        _ = _ := congrArg (fun r : ℝ => r + ∫ x, h x ∂μ) h₂
    exact h₃.trans (by dsimp only [f,g,h]; simp only [integral_const_mul])
  rw [hGE] at hBound
  linarith only [hWeak,hBound]

end
end EMClassification
#print axioms EMClassification.horizon_log_caccioppoli

