import TOD6_HORIZON_WEAK_DIVERGENCE_ACCEPTS_LIPSCHITZ_R2
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

open Set Filter Function MeasureTheory
open scoped Topology ENNReal
namespace EMClassification
noncomputable section

theorem horizon_bounded_on_finite_support_memLp
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (q : ℝ≥0∞) (f : X → E) (K : Set X)
    (hK : MeasurableSet K) (hFin : μ K < ∞)
    (hf : AEStronglyMeasurable f μ) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B)
    (hOff : ∀ x ∉ K, f x = 0) : MemLp f q μ := by
  have hEq : K.indicator f = f := by
    funext x
    by_cases hx : x ∈ K
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx,hOff x hx]
  let : IsFiniteMeasure (μ.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hFin⟩
  have hM : MemLp f q (μ.restrict K) := MemLp.of_bound hf.restrict B (Eventually.of_forall hB)
  rw [← hEq]
  exact (memLp_indicator_iff_restrict hK).mpr hM

theorem horizon_compact_lipschitz_fderiv_memLp
    (u : SpaceModel → ℝ) {C : NNReal} (hLip : LipschitzWith C u)
    (hK : HasCompactSupport u) (q : ℝ≥0∞) :
    MemLp (fderiv ℝ u) q (volume : Measure SpaceModel) := by
  apply horizon_bounded_on_finite_support_memLp volume q (fderiv ℝ u) (tsupport u)
    isClosed_closure.measurableSet hK.measure_lt_top (measurable_fderiv ℝ u).aestronglyMeasurable
    (fun x => norm_fderiv_le_of_lipschitz ℝ (x₀:=x) hLip)
  intro x hx
  exact image_eq_zero_of_notMem_tsupport (fun h => hx ((tsupport_fderiv_subset ℝ) h))

end
end EMClassification
#print axioms EMClassification.horizon_bounded_on_finite_support_memLp
#print axioms EMClassification.horizon_compact_lipschitz_fderiv_memLp