import TOD6_ACTUAL_HORIZON_FRAME_JOINT_R2
import TOD6_HORIZON_LORENTZ_GRAM_ACTUAL_TIME_R4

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

/-- The written true time direction is timelike wherever the
real chart inverse represents it. This is the distinguished
axis for the continuous return frames. -/
theorem actualWritten_horizon_direction_energy (p : M)
    {z : SpaceTimeModel} (hz : z ∈ (extChartAt STModel p).target) :
    let e := extChartAt STModel p
    let k := chartForward p (e.symm z) (H.timeDirection (e.symm z))
    chartB (coordTensor H.g p) z k k < 0 := by
  dsimp only
  let e := extChartAt STModel p
  let x := e.symm z
  let k := chartForward p x (H.timeDirection x)
  have he : e x = z := e.right_inv hz
  have hBack : mfderiv STModel STModel e.symm z k = H.timeDirection x := by
    rw [←he]
    exact chartBackward_forward p x (e.map_target hz) _
  rw [chartB_physical,hBack]
  exact H.timelike_direction x

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualWritten_horizon_direction_energy

