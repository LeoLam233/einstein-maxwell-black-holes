import DOC_ACTUAL_TAIL_SWEEP_SLOTS_R2
import STATIONARY_GENERATOR_PUSHFORWARD
import TOD4_ACTUAL_WRITTEN_PULLBACK_R2

/-! All time, space and mixed slots of the real pulled-back
stationary tensors agree along the original flow. This is a
near-cut written form independent of any quotient or global
DOC orientation. It applies to both g and the original F. -/
namespace EMClassification
open Set Filter Function
open scoped Manifold Topology ContDiff
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 2250000
local notation "E" => SpaceModel
local notation "V4" => SpaceTimeModel

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

def normRealFlowPullVector (t : ℝ) (x : E) (U : ℝ×E) : TVec (H.tailSweep (t,x)) :=
  U.1 • H.T (H.tailSweep (t,x))+H.tailSpatial t x U.2

def normRealFlowCutTensor (Q : MetricField M) (x : E) (U W : ℝ×E) : ℝ :=
  Q (H.selectedEnd.ι x) (U.1 • H.T (H.selectedEnd.ι x)+mfderiv CutModel STModel H.selectedEnd.ι x U.2)
    (W.1 • H.T (H.selectedEnd.ι x)+mfderiv CutModel STModel H.selectedEnd.ι x W.2)

theorem norm_real_stationary_flowbox_tensor
    (Q : MetricField M) (stationary : StationaryTensor H.flow Q)
    (t : ℝ) (x : E) (hx : H.R<‖x‖) (U W : ℝ×E) :
    Q (H.tailSweep (t,x)) (H.normRealFlowPullVector t x U) (H.normRealFlowPullVector t x W)=
      H.normRealFlowCutTensor Q x U W := by
  let y := H.selectedEnd.ι x
  let d := mfderiv STModel STModel (H.flow.eval t) y
  have hf : MDifferentiableAt STModel STModel (H.flow.eval t) y :=
    (stationary t).1.contMDiffAt.mdifferentiableAt (by simp)
  have space (A : E) : H.tailSpatial t x A=d (mfderiv CutModel STModel H.selectedEnd.ι x A) := by
    unfold tailSpatial
    rw [mfderiv_comp x hf (H.tailCut_diff hx)]
    rfl
  have time : d (H.T y)=H.T (H.tailSweep (t,x)) :=
    stationaryGenerator_pushforward H.flow H.T H.complete_generator t y hf
  have both (A : ℝ×E) : H.normRealFlowPullVector t x A=
      d (A.1 • H.T y+mfderiv CutModel STModel H.selectedEnd.ι x A.2) := by
    unfold normRealFlowPullVector
    rw [map_add,map_smul,time,space]
    rfl
  rw [both,both]
  exact ((stationary t).2 y _ _).symm

theorem norm_real_stationary_flowbox_chart_pull
    (Q : MetricField M) (stationary : StationaryTensor H.flow Q)
    (p : M) (t : ℝ) (x : E) (hx : H.R<‖x‖)
    (hp : H.tailSweep (t,x)∈(extChartAt STModel p).source) (U W : ℝ×E) :
    let J := fderiv ℝ (H.tailWrite p) (t,x)
    chartB (coordTensor Q p) (H.tailWrite p (t,x)) (J U) (J W)=
      H.normRealFlowCutTensor Q x U W := by
  intro J
  let y := H.tailSweep (t,x)
  have read (U : ℝ×E) : J U=chartForward p y (H.normRealFlowPullVector t x U) :=
    H.tailWrite_slots p hx hp U.1 U.2
  rw [read,read]
  calc
    _=Q y (H.normRealFlowPullVector t x U) (H.normRealFlowPullVector t x W) :=
      by
        have q : (extChartAt STModel p).symm (H.tailWrite p (t,x))=y :=
          (extChartAt STModel p).left_inv hp
        have j (A : TVec y) : mfderiv STModel STModel (extChartAt STModel p).symm
            (H.tailWrite p (t,x)) (chartForward p y A)=A :=
          physicalTangent_chart_right_inverse_at_source p y hp A
        rw [chartB_physical,j,j,q]
    _=H.normRealFlowCutTensor Q x U W :=
      H.norm_real_stationary_flowbox_tensor Q stationary t x hx U W

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_real_stationary_flowbox_tensor
#print axioms EMClassification.ClassificationInput.norm_real_stationary_flowbox_chart_pull

