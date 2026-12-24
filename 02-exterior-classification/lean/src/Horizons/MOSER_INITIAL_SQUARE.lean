import TOD6_HORIZON_CONTINUOUS_MOSER_READ_R2
import TOD6_HORIZON_FRACTION_POINCARE_R4

open Set Filter MeasureTheory Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- A compact-cutoff Poincaré estimate turns a logarithmic
zero set of positive fraction into a uniform initial square
moment for W = 1 + z₊. -/
theorem horizon_moser_initial_square_bound
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (Z : X → ℝ) {E : Set X} (m σ : ℝ) (hσ : 0 < σ)
    (hVol : σ*(μ univ).toReal ≤ (μ E).toReal)
    (hZero : ∀ᵐ x ∂(μ.restrict E), max 0 (Z x) = 0)
    (hF : Integrable (fun x => (max 0 (Z x))^2) μ)
    (hVar : Integrable (fun x => (max 0 (Z x)-m)^2) μ)
    (hW : Integrable (fun x => (1+max 0 (Z x))^2) μ) :
    (∫ x, (1+max 0 (Z x))^2 ∂μ) ≤
      2*(μ univ).toReal + 2*(2+2/σ)*(∫ x, (max 0 (Z x)-m)^2 ∂μ) := by
  have hP := horizon_fraction_poincare_integral μ E (fun x => max 0 (Z x))
    m σ hσ hVol hZero hF hVar
  have hPt : ∀ᵐ x ∂μ, (1+max 0 (Z x))^2 ≤ 2+2*(max 0 (Z x))^2 := by
    apply Eventually.of_forall
    intro x
    nlinarith only [sq_nonneg (max 0 (Z x)-1)]
  have hG : Integrable (fun x => 2+2*(max 0 (Z x))^2) μ :=
    (integrable_const 2).add (hF.const_mul 2)
  have hI := integral_mono_ae hW hG hPt
  have hSum :=
    integral_add (integrable_const (μ:=μ) (2:ℝ)) (hF.const_mul 2)
  change (∫ x, 2+2*(max 0 (Z x))^2 ∂μ) =
    (∫ _ : X, (2:ℝ) ∂μ) + ∫ x, 2*(max 0 (Z x))^2 ∂μ at hSum
  rw [hSum,integral_const,smul_eq_mul,integral_const_mul] at hI
  change _ ≤ (μ univ).toReal * 2 + 2*(∫ x, (max 0 (Z x))^2 ∂μ) at hI
  nlinarith only [hI,hP]

end
end EMClassification
#print axioms EMClassification.horizon_moser_initial_square_bound

