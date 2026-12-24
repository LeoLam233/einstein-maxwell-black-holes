import GEODESIC_ACTUAL_PARALLEL_TRANSPORT_R4
import GEODESIC_ACTUAL_NORMAL_ENERGY
import GEODESIC_ACTUAL_NORMAL_STATION

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel 1 M]

/-- Pairing of two continuous original tangent fields in the original
metric is continuous in spacetime, not just in stationary time. -/
theorem actualContinuousDirection_pair (g : MetricField M) (hg : SmoothTwoTensor g)
    (V W : (x : M) → TVec x) (hV : ContinuousDirection V) (hW : ContinuousDirection W) :
    Continuous (fun x => g x (V x) (W x)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let e := extChartAt STModel p
  let C : SpaceTimeModel → SpaceTimeModel := fun z => chartForward p (e.symm z) (V (e.symm z))
  let D : SpaceTimeModel → SpaceTimeModel := fun z => chartForward p (e.symm z) (W (e.symm z))
  have hC : ContinuousOn C e.target := hV p
  have hD : ContinuousOn D e.target := hW p
  have hM := (actualChartB_smooth g hg p).continuousOn
  have he : p ∈ e.source := mem_extChartAt_source p
  have hz : e p ∈ e.target := e.map_source he
  have hQ : ContinuousOn (fun z => chartB (coordTensor g p) z (C z) (D z)) e.target :=
    (hM.clm_apply hC).clm_apply hD
  have hP : ContinuousAt (fun x => chartB (coordTensor g p) (e x) (C (e x)) (D (e x))) p :=
    (hQ.continuousAt ((isOpen_extChartAt_target p).mem_nhds hz)).comp
      ((continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds he))
  apply hP.congr
  filter_upwards [(isOpen_extChartAt_source p).eventually_mem he] with x hx
  dsimp only [C,D]
  rw [e.left_inv hx]
  rw [chartB_read_at_source g p x hx,chartBackward_forward p x hx,chartBackward_forward p x hx]

end
end EMClassification
#print axioms EMClassification.actualContinuousDirection_pair
