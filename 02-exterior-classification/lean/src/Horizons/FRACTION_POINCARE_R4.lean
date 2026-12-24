import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
namespace EMClassification
noncomputable section
variable {X : Type*} [MeasurableSpace X]

/-- The missing normalization step in the fraction Poincaré inequality:
a genuine zero set charges the squared mean to the variance. The factor
is uniform when the zero set has a fixed positive volume fraction. -/
theorem horizon_fraction_poincare_integral
    (μ : Measure X) [IsFiniteMeasure μ] (E : Set X)
    (f : X → ℝ) (m σ : ℝ) (hσ : 0 < σ)
    (hVol : σ * (μ univ).toReal ≤ (μ E).toReal)
    (hZero : ∀ᵐ x ∂(μ.restrict E), f x = 0)
    (hF : Integrable (fun x => f x ^ 2) μ)
    (hVar : Integrable (fun x => (f x-m)^2) μ) :
    (∫ x, f x^2 ∂μ) ≤ (2+2/σ) * (∫ x, (f x-m)^2 ∂μ) := by
  have hA : ∫ x in E, (f x-m)^2 ∂μ = (μ E).toReal * m^2 := by
    calc
      _ = ∫ _ : X in E, m^2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [hZero] with x hx
        rw [hx]
        ring
      _ = _ := by rw [setIntegral_const,smul_eq_mul]; rfl
  have hv : (μ E).toReal * m^2 ≤ ∫ x, (f x-m)^2 ∂μ := by
    rw [← hA]
    exact setIntegral_le_integral hVar (Eventually.of_forall fun _ => sq_nonneg _)
  have hm : (μ univ).toReal * m^2 ≤ (∫ x, (f x-m)^2 ∂μ)/σ := by
    apply (le_div_iff₀ hσ).2
    have h := mul_le_mul_of_nonneg_right hVol (sq_nonneg m)
    calc
      _ = (σ*(μ univ).toReal)*m^2 := by ring
      _ ≤ _ := h.trans hv
  have hPt : ∀ᵐ x ∂μ, f x^2 ≤ 2*(f x-m)^2+2*m^2 := by
    apply Eventually.of_forall
    intro x
    nlinarith only [sq_nonneg (f x-2*m)]
  let F := fun x => 2*(f x-m)^2
  let G : X → ℝ := fun _ => 2*m^2
  have hFI : Integrable F μ := hVar.const_mul 2
  have hGI : Integrable G μ := integrable_const _
  have hI := integral_mono_ae hF (hFI.add hGI) (show ∀ᵐ x ∂μ, f x^2 ≤ (F+G) x from hPt)
  have hA' : (∫ x, f x^2 ∂μ) ≤ (∫ x, F x ∂μ) + (∫ x, G x ∂μ) :=
    hI.trans_eq (integral_add hFI hGI)
  clear hI
  have hI := hA'
  dsimp only [F,G] at hI
  rw [integral_const_mul,integral_const,smul_eq_mul] at hI
  change _ ≤ 2*(∫ x, (f x-m)^2 ∂μ) + (μ univ).toReal*(2*m^2) at hI
  simp only [div_eq_mul_inv,add_mul] at hm ⊢
  nlinarith only [hI,hm]

end
end EMClassification
#print axioms EMClassification.horizon_fraction_poincare_integral

