import TOD2_NORM_HARMONIC_ACTUAL_ORIGINAL_STATIONARY_PULL_SMOOTH_FIELDS_R2
import TOD4_ACTUAL_DUAL_CHART_R6
import integration_tod3.RestActualSpatialSectionCoordinates

/-! This is the actual derivative transition of the full flow-box,
not an independent family of four-by-four matrices. -/
namespace EMClassification
open Set Filter Function Matrix
open EMClassification.Tod4 EMClassification.Tod3.ChartCovariance
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def ClassificationInput.normTailPhysicalPoint
    (H:ClassificationInput (M:=M) (S:=S)) (z:SpaceTimeModel) : M :=
  H.tailSweep (normOriginalTailFrame.symm z)

theorem ClassificationInput.norm_tail_physical_point_continuousAt
    (H:ClassificationInput (M:=M) (S:=S)) (z:SpaceTimeModel)
    (X:H.R<‖(normOriginalTailFrame.symm z).2‖) :
    ContinuousAt H.normTailPhysicalPoint z :=
  (H.norm_actual_original_selected_tailSweep_continuousAt (normOriginalTailFrame.symm z) X).comp
    normOriginalTailFrame.symm.continuous.continuousAt

theorem ClassificationInput.norm_realTailChart_read
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (z:SpaceTimeModel) :
    H.normRealTailChart p z=extChartAt STModel p (H.normTailPhysicalPoint z) := rfl

theorem ClassificationInput.norm_actual_tail_jacobian_transition
    (H:ClassificationInput (M:=M) (S:=S)) (p q:M) (z:SpaceTimeModel)
    (X:H.R<‖(normOriginalTailFrame.symm z).2‖)
    (hp:H.normTailPhysicalPoint z∈(extChartAt STModel p).source)
    (hq:H.normTailPhysicalPoint z∈(extChartAt STModel q).source) :
    fderiv ℝ (H.normRealTailChart q) z =
      (actualTransitionJacobian p q (H.normTailPhysicalPoint z)).comp
        (fderiv ℝ (H.normRealTailChart p) z) := by
  let e := extChartAt STModel p
  let f := extChartAt STModel q
  let F := f ∘ e.symm
  have hd : DifferentiableAt ℝ F (H.normRealTailChart p z) := by
    rw [H.norm_realTailChart_read]
    exact (actualTransition_contDiffAt_two hp hq).differentiableAt (by decide)
  have hp' : DifferentiableAt ℝ (H.normRealTailChart p) z :=
    (H.norm_real_tailChart_CTop p z X hp).differentiableAt (by simp)
  have D := hd.hasFDerivAt.comp z hp'.hasFDerivAt
  have Eq : H.normRealTailChart q =ᶠ[𝓝 z] F ∘ H.normRealTailChart p := by
    filter_upwards [(H.norm_tail_physical_point_continuousAt z X).eventually
      ((isOpen_extChartAt_source p).mem_nhds hp)] with w hw
    change f (H.normTailPhysicalPoint w)=f (e.symm (e (H.normTailPhysicalPoint w)))
    rw [e.left_inv hw]
  exact (D.congr_of_eventuallyEq Eq).fderiv

def ClassificationInput.normTailRealJacobianDet
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (z:SpaceTimeModel) : ℝ :=
  (writtenCoordMatrix (fderiv ℝ (H.normRealTailChart p) z)).det

theorem ClassificationInput.norm_actual_tail_jacobian_det_transition
    (H:ClassificationInput (M:=M) (S:=S)) (p q:M) (z:SpaceTimeModel)
    (X:H.R<‖(normOriginalTailFrame.symm z).2‖)
    (hp:H.normTailPhysicalPoint z∈(extChartAt STModel p).source)
    (hq:H.normTailPhysicalPoint z∈(extChartAt STModel q).source) :
    H.normTailRealJacobianDet q z =
      orientationTransitionDet p q (H.normTailPhysicalPoint z) * H.normTailRealJacobianDet p z := by
  unfold ClassificationInput.normTailRealJacobianDet
  rw [H.norm_actual_tail_jacobian_transition p q z X hp hq,writtenCoordMatrix_mul,Matrix.det_mul]
  rfl

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_tail_physical_point_continuousAt
#print axioms EMClassification.ClassificationInput.norm_realTailChart_read
#print axioms EMClassification.ClassificationInput.norm_actual_tail_jacobian_transition
#print axioms EMClassification.ClassificationInput.norm_actual_tail_jacobian_det_transition
