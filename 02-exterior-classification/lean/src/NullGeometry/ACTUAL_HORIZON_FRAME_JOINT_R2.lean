import TOD6_ACTUAL_WRITTEN_BILINEAR_FILTER
import TOD6_HORIZON_LORENTZ_GRAM_CONTINUOUS_R7

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Joint continuity for the moving physical frame follows from
the original finite sum of chart metric coefficients. -/
theorem actualWritten_horizon_joint_at (p : M)
    {z₀ : SpaceTimeModel} (hz₀ : z₀ ∈ (extChartAt STModel p).target) :
    HorizonFrameJointAt (chartB (coordTensor H.g p)) z₀ := by
  intro e v he hv
  exact H.actualWritten_chartB_eval_tendsto_filter p hz₀ tendsto_id he.tendsto hv.tendsto

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualWritten_horizon_joint_at

