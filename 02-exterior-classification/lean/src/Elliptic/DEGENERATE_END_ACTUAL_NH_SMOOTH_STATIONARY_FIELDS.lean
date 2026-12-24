import TOD4_DEGENERATE_END_ACTUAL_NH_PHYSICAL_WEIGHTED_MAXWELL_ROWS_R2
import TOD4_DEGENERATE_END_ACTUAL_NH_NATIVE_AFFINE_TRACE_CANCELLATION
import integration_tod3.StationaryActualGenericChartMetric

/-! The actual limiting near-horizon chart data have smooth
angular coefficients. All coordinate regularity below is
produced from these same eight coefficients, not imposed on
separately chosen Christoffel and inverse fields. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix EMClassification.WedgeEdge
open EMClassification.Tod3.StationaryPrimitive EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

structure ActualSmoothNHWrittenData (U : Set SpaceTimeModel) where
  ellV : SpaceTimeModel→ℝ
  h₁ : SpaceTimeModel→ℝ
  h₂ : SpaceTimeModel→ℝ
  a : SpaceTimeModel→ℝ
  b : SpaceTimeModel→ℝ
  c : SpaceTimeModel→ℝ
  ψ : SpaceTimeModel→ℝ
  ζ : SpaceTimeModel→ℝ
  ellC : ContDiffOn ℝ ∞ ellV U
  h₁C : ContDiffOn ℝ ∞ h₁ U
  h₂C : ContDiffOn ℝ ∞ h₂ U
  aC : ContDiffOn ℝ ∞ a U
  bC : ContDiffOn ℝ ∞ b U
  cC : ContDiffOn ℝ ∞ c U
  ψC : ContDiffOn ℝ ∞ ψ U
  ζC : ContDiffOn ℝ ∞ ζ U
  positive : ∀ x∈U,0<gncScreenDet (a x) (b x) (c x)
  time : ∀ x∈U,chartPartial ellV x 0=0 ∧ chartPartial h₁ x 0=0 ∧ chartPartial h₂ x 0=0 ∧
    chartPartial a x 0=0 ∧ chartPartial b x 0=0 ∧ chartPartial c x 0=0
  radial : ∀ x∈U,chartPartial ellV x 1=0 ∧ chartPartial h₁ x 1=0 ∧ chartPartial h₂ x 1=0 ∧
    chartPartial a x 1=0 ∧ chartPartial b x 1=0 ∧ chartPartial c x 1=0

namespace ActualSmoothNHWrittenData

variable {U : Set SpaceTimeModel} (P : ActualSmoothNHWrittenData U)

def metric : Cov2 := actualNHTailMetric P.ellV P.h₁ P.h₂ P.a P.b P.c

def field : Cov2 := actualNHTailMaxwellForm P.ψ P.ζ

theorem metric_smooth (i j : Ix4) : ContDiffOn ℝ ∞ (fun y=>P.metric y i j) U := by
  have R : ContDiffOn ℝ ∞ (axisRead 1) U := (axisRead 1).contDiff.contDiffOn
  have L := R.mul (R.mul P.ellC)
  have X := R.mul P.h₁C
  have Y := R.mul P.h₂C
  fin_cases i <;> fin_cases j <;>
    first
    | exact L
    | exact X
    | exact Y
    | exact P.aC
    | exact P.bC
    | exact P.cC
    | exact (contDiffOn_const (c:=(0:ℝ)))
    | exact (contDiffOn_const (c:=(1:ℝ)))

theorem metric_lorentz_det (x : SpaceTimeModel) (X : x∈U) : (P.metric x).det<0 := by
  unfold metric actualNHTailMetric gncWrittenMetric
  rw [gnc_actual_written_null_screen_metric_det]
  exact neg_neg_of_pos (P.positive x X)

theorem metric_time_partial_zero (o : IsOpen U) (x : SpaceTimeModel) (X : x∈U) (i j : Ix4) :
    chartPartial (fun y=>P.metric y i j) x 0=0 := by
  obtain ⟨L,H₁,H₂,A,B,C⟩ := P.time x X
  have l := actualNH_same_written_radial_square_partial P.ellV x 0
    ((P.ellC.contDiffAt (o.mem_nhds X)).differentiableAt (by simp))
  have h₁ := actualNH_same_written_radial_factor_partial P.h₁ x 0
    ((P.h₁C.contDiffAt (o.mem_nhds X)).differentiableAt (by simp))
  have h₂ := actualNH_same_written_radial_factor_partial P.h₂ x 0
    ((P.h₂C.contDiffAt (o.mem_nhds X)).differentiableAt (by simp))
  simp [L] at l
  simp [H₁] at h₁
  simp [H₂] at h₂
  fin_cases i <;> fin_cases j <;>
    first
    | exact l
    | exact h₁
    | exact h₂
    | exact A
    | exact B
    | exact C
    | simp [metric,actualNHTailMetric,gncWrittenMetric,gncMetricMat,chartPartial]

theorem field_smooth (o : IsOpen U) (i j : Ix4) : ContDiffOn ℝ ∞ (fun y=>P.field y i j) U := by
  have R : ContDiffOn ℝ ∞ (axisRead 1) U := (axisRead 1).contDiff.contDiffOn
  have X := R.mul (actual_chartPartial_smoothCoefficients P.ψ U o P.ψC 2)
  have Y := R.mul (actual_chartPartial_smoothCoefficients P.ψ U o P.ψC 3)
  fin_cases i <;> fin_cases j <;>
    first
    | exact P.ψC
    | exact P.ψC.neg
    | exact P.ζC
    | exact P.ζC.neg
    | exact X
    | exact X.neg
    | exact Y
    | exact Y.neg
    | exact (contDiffOn_const (c:=(0:ℝ)))

theorem field_skew (x : SpaceTimeModel) (i j : Ix4) :
    P.field x i j= -P.field x j i := by
  fin_cases i <;> fin_cases j <;> simp [field,actualNHTailMaxwellForm]

end ActualSmoothNHWrittenData
end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ActualSmoothNHWrittenData.metric_smooth
#print axioms EMClassification.Tod4.ActualSmoothNHWrittenData.metric_lorentz_det
#print axioms EMClassification.Tod4.ActualSmoothNHWrittenData.metric_time_partial_zero
#print axioms EMClassification.Tod4.ActualSmoothNHWrittenData.field_smooth
#print axioms EMClassification.Tod4.ActualSmoothNHWrittenData.field_skew
