import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos

namespace EMClassification.Tod4
open Set Filter Function Topology MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

/-- The weak test is on the actual angular open set, so continuity and
full support recover its pointwise value without invoking a boundary
test or adding any vanishing data outside this room. -/
theorem c30rTod5_the_same_continuous_angular_divergence_with_all_compact_smooth_zero_tests_vanishes_on_its_actual_open_room
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
    [MeasurableSpace E][BorelSpace E]
    (μ:Measure E)[IsLocallyFiniteMeasure μ][μ.IsOpenPosMeasure]
    (U:Set E)(Uo:IsOpen U)(f:E→ℝ)(fc:Continuous f)
    (weak:∀p:E→ℝ,ContDiff ℝ ∞ p→HasCompactSupport p→tsupport p⊆U→
      ∫ x in U,f x*p x ∂μ=0):
    EqOn f 0 U := by
  classical
  have h:=Uo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ:=μ)
    (f:=f) (fc.locallyIntegrable.locallyIntegrableOn U) ?_
  · have h':f=ᵐ[μ.restrict U] (fun _=>0):=(ae_restrict_iff' Uo.measurableSet).mpr h
    exact Measure.eqOn_open_of_ae_eq h' Uo fc.continuousOn continuousOn_const
  · intro p ps pc pt
    rw [←weak p ps pc pt,←integral_indicator Uo.measurableSet]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    by_cases X:x∈U
    · rw [indicator_of_mem X]
      change p x*f x=f x*p x
      ring
    · have h:p x=0:=image_eq_zero_of_notMem_tsupport (fun t=>X (pt t))
      rw [indicator_of_notMem X]
      change p x • f x=0
      rw [h,zero_smul]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_continuous_angular_divergence_with_all_compact_smooth_zero_tests_vanishes_on_its_actual_open_room