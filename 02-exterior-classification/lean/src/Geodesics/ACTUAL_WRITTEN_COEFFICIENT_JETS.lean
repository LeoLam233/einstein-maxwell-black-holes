import STATIONARY_WRITTEN_CHART_CORE_R3
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set
open scoped Manifold ContDiff
namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- The exact coefficients used by the original Einstein--Maxwell and
geodesic definitions are smooth on the true extended chart target. -/
theorem actualWrittenMetric_coefficient_contDiffOn
    (g : MetricField M) (hg : SmoothTwoTensor g) (p : M) (i j : Ix4) :
    ContDiffOn ℝ ∞ (fun z => coordTensor g p z i j) (extChartAt STModel p).target :=
  hg p (eAxis i) (eAxis j)

/-- The actual chartPartial operations entering the Christoffel formula
use genuine FrÃ©chet derivatives on the same real open target. -/
theorem actualWrittenMetric_chartPartial_contDiffOn
    (g : MetricField M) (hg : SmoothTwoTensor g) (p : M) (i j k : Ix4) :
    ContDiffOn ℝ ∞ (fun z => chartPartial (fun y => coordTensor g p y i j) z k)
      (extChartAt STModel p).target := by
  let U := (extChartAt STModel p).target
  let f : SpaceTimeModel → ℝ := fun z => coordTensor g p z i j
  have hf : ContDiffOn ℝ ∞ f U := actualWrittenMetric_coefficient_contDiffOn g hg p i j
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen (isOpen_extChartAt_target p) (by simp)
  let L : (SpaceTimeModel →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (eAxis k)
  exact L.contDiff.contDiffOn.comp hd (fun _ _ => Set.mem_univ _)

end EMClassification

#print axioms EMClassification.actualWrittenMetric_coefficient_contDiffOn
#print axioms EMClassification.actualWrittenMetric_chartPartial_contDiffOn
