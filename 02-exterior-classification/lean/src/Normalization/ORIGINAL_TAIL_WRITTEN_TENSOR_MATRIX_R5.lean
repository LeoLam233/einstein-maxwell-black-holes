import TOD2_NORM_ORIGINAL_STATIONARY_FLOWBOX_TENSORS_R3
import TOD2_NORM_ORIGINAL_TAIL_WRITE_JET_R3
import TOD6_WEIGHTED_GRAPH_DENSITY_READ_R2
import TOD4_FIXED_CHART_STATIONARY_HODGE_R2

/-! Fixed original product coordinates for g and F near the
initial section. Local ambient charts only witness how each
point is written; they do not change the Cartesian fields or
the orientation of the product chart. -/
namespace EMClassification
open Set Filter Function Tod4 Matrix
open scoped Manifold Topology ContDiff BigOperators Matrix
noncomputable section
set_option maxRecDepth 4350
set_option maxHeartbeats 2400000
local notation "E" => SpaceModel
local notation "V4" => SpaceTimeModel

def normOriginalTailFrame : (ℝ×E)≃L[ℝ]V4 := fluxBoxFrame 1 (by norm_num)

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

def normRealTailChart (p : M) (z : V4) : V4 :=
  H.tailWrite p (normOriginalTailFrame.symm z)

def normRealTailWrittenTensor (Q : MetricField M) (z : V4) (i j : Ix4) : ℝ :=
  H.normRealFlowCutTensor Q (normOriginalTailFrame.symm z).2
    (normOriginalTailFrame.symm (eAxis i)) (normOriginalTailFrame.symm (eAxis j))

theorem norm_real_tailChart_CTop (p : M) (z : V4)
    (hx : H.R<‖(normOriginalTailFrame.symm z).2‖)
    (hp : H.tailSweep (normOriginalTailFrame.symm z)∈(extChartAt STModel p).source) :
    ContDiffAt ℝ ∞ (H.normRealTailChart p) z :=
  (H.norm_original_tailWrite_contDiffAt p _ _ hx hp).comp z
    normOriginalTailFrame.symm.toContinuousLinearMap.contDiff.contDiffAt

theorem norm_real_tailChart_matrix_pull
    (Q : MetricField M) (stationary : StationaryTensor H.flow Q) (p : M) (z : V4)
    (hx : H.R<‖(normOriginalTailFrame.symm z).2‖)
    (hp : H.tailSweep (normOriginalTailFrame.symm z)∈(extChartAt STModel p).source) :
    let J := fluxTransferMatrix (fderiv ℝ (H.normRealTailChart p) z)
    H.normRealTailWrittenTensor Q z=J.transpose*coordTensor Q p (H.normRealTailChart p z)*J := by
  intro J
  let a := normOriginalTailFrame.symm z
  have reg := (H.norm_original_tailWrite_contDiffAt p a.1 a.2 hx hp).differentiableAt (by simp)
  have der : fderiv ℝ (H.normRealTailChart p) z=
      (fderiv ℝ (H.tailWrite p) a).comp normOriginalTailFrame.symm.toContinuousLinearMap :=
    (reg.hasFDerivAt.comp z normOriginalTailFrame.symm.toContinuousLinearMap.hasFDerivAt).fderiv
  ext i j
  unfold J
  rw [fluxTransferMatrix_pair,der]
  exact (H.norm_real_stationary_flowbox_chart_pull Q stationary p a.1 a.2 hx hp
    (normOriginalTailFrame.symm (eAxis i)) (normOriginalTailFrame.symm (eAxis j))).symm

theorem norm_real_tailChart_matrix_nonsingular
    (p : M) (z : V4)
    (hx : H.R<‖(normOriginalTailFrame.symm z).2‖)
    (hf : H.TailFloor (normOriginalTailFrame.symm z).2)
    (hp : H.tailSweep (normOriginalTailFrame.symm z)∈(extChartAt STModel p).source) :
    (fluxTransferMatrix (fderiv ℝ (H.normRealTailChart p) z)).det≠0 := by
  let a := normOriginalTailFrame.symm z
  let Q := (fderiv ℝ (H.tailWrite p) a).comp normOriginalTailFrame.symm.toContinuousLinearMap
  have reg := (H.norm_original_tailWrite_contDiffAt p a.1 a.2 hx hp).differentiableAt (by simp)
  have der : fderiv ℝ (H.normRealTailChart p) z=Q :=
    (reg.hasFDerivAt.comp z normOriginalTailFrame.symm.toContinuousLinearMap.hasFDerivAt).fderiv
  obtain ⟨D,hD⟩ := H.tailWrite_leftInverse p (t:=a.1) (u:=a.2) hx hf hp
  have invAt (v : ℝ×E) : D (fderiv ℝ (H.tailWrite p) a v)=v := hD v
  let L := normOriginalTailFrame.toContinuousLinearMap.comp D
  have JL : L.comp Q=ContinuousLinearMap.id ℝ V4 := by
    apply ContinuousLinearMap.ext
    intro u
    change normOriginalTailFrame (D ((fderiv ℝ (H.tailWrite p) a) (normOriginalTailFrame.symm u)))=u
    rw [invAt,normOriginalTailFrame.apply_symm_apply]
  have h : (writtenCoordMatrix L).det * (writtenCoordMatrix Q).det=1 := by
    rw [←Matrix.det_mul,←writtenCoordMatrix_mul,JL,writtenCoordMatrix_id,Matrix.det_one]
  rw [der]
  have hEq : fluxTransferMatrix Q=writtenCoordMatrix Q := by
    ext i j
    exact fluxTransferMatrix_apply Q i j
  rw [hEq]
  intro h0
  rw [h0,mul_zero] at h
  exact zero_ne_one h

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_real_tailChart_CTop
#print axioms EMClassification.ClassificationInput.norm_real_tailChart_matrix_pull
#print axioms EMClassification.ClassificationInput.norm_real_tailChart_matrix_nonsingular

