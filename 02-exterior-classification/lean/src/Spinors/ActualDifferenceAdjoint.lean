import integration_tod3.SpinActualWeakDerivative
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Group.Integral

/-! Exact test transfer for a true coordinate difference quotient
and its pointwise slope limit on smooth tests. The two translation
sides use the same Haar/Lebesgue measure. -/
namespace EMClassification.Tod3.SpinWeak

open Set Filter Function MeasureTheory TopologicalSpace
open scoped Topology ContDiff
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def actualChartDifference (u : E→ℝ) (v : E) (h : ℝ) (x : E) : ℝ :=
  (u (x+h • v)-u x)/h

theorem smooth_translated_chart_test {Ω : Opens E} {φ : E→ℝ}
    (hφ : SmoothLocalTest Ω φ) (b : E) :
    SmoothLocalTest ⊤ (fun x=>φ (x+b)) := by
  let R : E→E := fun x=>x+b
  let S : E→E := fun y=>y-b
  have RC : ContDiff ℝ ∞ R := contDiff_id.add contDiff_const
  have SC : Continuous S := continuous_id.sub continuous_const
  have K := hφ.2.1.isCompact.image SC
  have inc : tsupport (φ ∘ R)⊆S '' tsupport φ := by
    apply closure_minimal _ K.isClosed
    intro y hy
    exact ⟨R y,subset_tsupport φ hy,add_sub_cancel_right y b⟩
  exact ⟨hφ.1.comp RC,K.of_isClosed_subset (isClosed_tsupport _) inc,subset_univ _⟩

theorem actualChartDifference_tendsto_directional {u : E→ℝ} (v x : E)
    (hu : DifferentiableAt ℝ u x) (h : ℕ→ℝ) (hh : ∀ n,h n≠0)
    (hr : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n=>actualChartDifference u v (h n) x) atTop (𝓝 (chartDirectional v u x)) := by
  let L := fun t : ℝ=>u (x+t • v)
  have X : HasDerivAt (fun t : ℝ=>x+t • v) v 0 := by
    change HasDerivAt ((fun _ : ℝ=>x)+(fun t : ℝ=>id t • v)) v 0
    simpa only [zero_add,one_smul] using (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id (0:ℝ)).smul_const v)
  have D : HasDerivAt L (chartDirectional v u x) 0 := by
    have e : x+(0:ℝ) • v=x := by simp only [zero_smul,add_zero]
    have U : HasFDerivAt u (fderiv ℝ u x) (x+(0:ℝ) • v) := e.symm ▸ hu.hasFDerivAt
    exact U.comp_hasDerivAt 0 X
  have T : Tendsto h atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr,Eventually.of_forall hh⟩
  have V : Tendsto (fun n=>(h n)⁻¹ • (L (0+h n)-L 0)) atTop (𝓝 (chartDirectional v u x)) :=
    D.tendsto_slope_zero.comp T
  simpa only [L,zero_add,zero_smul,smul_eq_mul,add_zero,←div_eq_inv_mul,actualChartDifference] using V

variable [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} [μ.IsAddHaarMeasure]

set_option maxHeartbeats 1200000 in
theorem actualChartDifference_adjoint {Ω : Opens E} {u φ : E→ℝ} (uI : Integrable u μ)
    (hφ : SmoothLocalTest Ω φ) (v : E) (h : ℝ) :
    (∫ x,actualChartDifference u v h x*φ x ∂μ)
      =-(∫ x,actualChartDifference φ v (-h) x*u x ∂μ) := by
  have I₀ : Integrable (fun y=>φ y*u y) μ :=
    hφ.integrable_mul (uI.locallyIntegrable.locallyIntegrableOn _)
  have I₁ : Integrable (fun y=>φ y*u (y+h • v)) μ :=
    hφ.integrable_mul ((uI.comp_add_right (h • v)).locallyIntegrable.locallyIntegrableOn _)
  have I₂ : Integrable (fun y=>φ (y+(-h) • v)*u y) μ :=
    (smooth_translated_chart_test hφ ((-h) • v)).integrable_mul (uI.locallyIntegrable.locallyIntegrableOn _)
  have T : (∫ y,φ y*u (y+h • v) ∂μ)=(∫ y,φ (y+(-h) • v)*u y ∂μ) := by
    simpa only [neg_smul,add_neg_cancel_right] using
      integral_add_right_eq_self (μ:=μ) (fun y=>φ (y+(-h) • v)*u y) (h • v)
  have L (x : E) : actualChartDifference u v h x*φ x
      = (φ x*u (x+h • v)-φ x*u x)/h := by
    unfold actualChartDifference
    ring
  have R (x : E) : actualChartDifference φ v (-h) x*u x
      = (φ (x+(-h) • v)*u x-φ x*u x)/(-h) := by
    unfold actualChartDifference
    ring
  simp_rw [L,R]
  rw [integral_div,integral_div,integral_sub I₁ I₀,integral_sub I₂ I₀,T,div_neg,neg_neg]

#print axioms actualChartDifference_tendsto_directional
#print axioms actualChartDifference_adjoint
end
end EMClassification.Tod3.SpinWeak

