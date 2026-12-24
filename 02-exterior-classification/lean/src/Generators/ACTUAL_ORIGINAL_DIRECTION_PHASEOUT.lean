import RAY_ACTUAL_FLIGHT_IN_CAUSAL_R3
import GEODESIC_ACTUAL_NORMAL_STATION

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.original_flightDirection_phaseOut_written
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (x v : SpaceTimeModel)
    (hx : x ∈ (extChartAt STModel p).target) :
    H.flightDirection (phaseOut p (x,v)) =
      chartB (coordTensor H.g p) x v (writtenTime H.timeDirection p x) := by
  let e := extChartAt STModel p
  have h := chartB_read_time H.g H.timeDirection p (e.symm x) (e.map_target hx) v
  change chartB (coordTensor H.g p) (e (e.symm x)) v
      (writtenTime H.timeDirection p (e (e.symm x))) =
    H.g (e.symm x) (mfderiv STModel STModel e.symm (e (e.symm x)) v)
      (H.timeDirection (e.symm x)) at h
  rw [e.right_inv hx] at h
  exact h.symm

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_flightDirection_phaseOut_written