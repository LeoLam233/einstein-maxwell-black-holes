import NULL_AREA_ACTUAL_BOX_METRIC
import GEODESIC_ACTUAL_CONNECTION_DIFFERENTIAL

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- Every coefficient of the original Lorentz metric pulled into
the actual affine box is smooth within its actual regular chart. -/
theorem nullArea_actual_affineMetric_contDiffAt
    (g : MetricField M) (hg : SmoothTwoTensor g) (p : M) (z₀ z : SpaceTimeModel)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (hz : z₀+L z ∈ (extChartAt STModel p).target) (i j : Ix4) :
    ContDiffAt ℝ 1 (fun x => nullFluxBoxMetric (coordTensor g p) z₀ L x i j) z := by
  have h₁ : ContDiffAt ℝ 1 (chartB (coordTensor g p)) (z₀+L z) :=
    ((actualChartB_smooth g hg p).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hz)).of_le (by simp)
  have hAff : ContDiffAt ℝ 1 (fun x : SpaceTimeModel => z₀+L x) z :=
    contDiffAt_const.add L.contDiff.contDiffAt
  have h2 : ContDiffAt ℝ 1 (fun x => chartB (coordTensor g p) (z₀+L x)) z :=
    by
      have hC := h₁.comp z hAff
      exact hC
  have he : (fun x => nullFluxBoxMetric (coordTensor g p) z₀ L x i j) =
      fun x => chartB (coordTensor g p) (z₀+L x) (L (eAxis i)) (L (eAxis j)) :=
    funext fun x => nullFluxBoxMetric_pair (coordTensor g p) z₀ L x i j
  rw [he]
  exact (h2.clm_apply contDiffAt_const).clm_apply contDiffAt_const

end
end EMClassification
#print axioms EMClassification.nullArea_actual_affineMetric_contDiffAt
