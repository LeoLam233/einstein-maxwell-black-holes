import integration_tod3.StationaryPrimitiveIntegral

/-! Exact evaluation of an operator-valued interval integral, with
its integrability supplied by compact-interval continuity. -/
namespace EMClassification.Tod3.StationaryPrimitive
open scoped Interval
open Set MeasureTheory
noncomputable section
variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

theorem actual_continuous_CLM_interval_read (G : ℝ→E→L[ℝ] B)
    (L : (E→L[ℝ] B)→L[ℝ] ℝ)
    (h : ContinuousOn G (Icc (0:ℝ) 1)) :
    L (∫ t in (0:ℝ)..1,G t)=∫ t in (0:ℝ)..1,L (G t) :=
  (L.intervalIntegral_comp_comm (h.intervalIntegrable_of_Icc (μ:=volume) zero_le_one)).symm

#print axioms actual_continuous_CLM_interval_read
end
end EMClassification.Tod3.StationaryPrimitive

