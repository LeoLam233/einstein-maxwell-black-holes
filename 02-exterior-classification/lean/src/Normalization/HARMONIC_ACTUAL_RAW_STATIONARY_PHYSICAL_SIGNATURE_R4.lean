import TOD2_NORM_HARMONIC_ACTUAL_ORIGINAL_RAW_SAME_FLOWBOX_R3
import TOD4_ACTUAL_LORENTZ_HODGE_SQUARE_R5
import integration_tod3.StationaryActualCoordinateEM

/-! The same real tail metrics are Lorentzian and the same real
Maxwell field is alternating. No endwise frame is assumed for the
new chart, and the old future stationary vector supplies its time
inequality. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open EMClassification.Tod3.ChartCovariance
open scoped Manifold ContDiff Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_raw_original_stationary_tensor_metric_symmetric
    (H:ClassificationInput (M:=M) (S:=S)) (z:SpaceTimeModel) :
    Matrix.transpose (H.normRealTailWrittenTensor H.g z)=H.normRealTailWrittenTensor H.g z := by
  ext i j
  apply H.norm_original_g_is_symmetric_at_physical_tangents

theorem ClassificationInput.norm_raw_original_stationary_tensor_twoby_two_alternates
    (H:ClassificationInput (M:=M) (S:=S)) (z:SpaceTimeModel) :
    Matrix.transpose (H.normRealTailWrittenTensor H.F z)= -(H.normRealTailWrittenTensor H.F z) := by
  let x:=(normOriginalTailFrame.symm z).2
  let y:=H.selectedEnd.ι x
  let L:=fun u:ℝ×SpaceModel=>u.1 • H.T y+mfderiv CutModel STModel H.selectedEnd.ι x u.2
  ext i j
  let u:=L (normOriginalTailFrame.symm (eAxis i))
  let v:=L (normOriginalTailFrame.symm (eAxis j))
  have Q := H.F_alt y (u+v)
  rw [show H.F y (u+v)=H.F y u+H.F y v from map_add (H.F y) u v] at Q
  simp only [_root_.add_apply] at Q
  rw [map_add (H.F y u) u v,map_add (H.F y v) u v] at Q
  change H.F y v u= -(H.F y u v)
  linarith only [Q,H.F_alt y u,H.F_alt y v]

set_option maxHeartbeats 1800000 in
theorem ClassificationInput.norm_raw_original_stationary_tensor_true_lorentz_frame
    (H:ClassificationInput (M:=M) (S:=S)) (z:SpaceTimeModel)
    (X:H.R<‖normOriginalRestDensitySpatialCL z‖)
    (F:H.TailFloor (normOriginalRestDensitySpatialCL z)) :
    ∃ A:FourMatrix,IsUnit A.det∧H.normRealTailWrittenTensor H.g z=A.transpose*ηLorentzFour*A := by
  let x:=normOriginalTailFrame.symm z
  let p:=H.tailSweep x
  let J:=fluxTransferMatrix (fderiv ℝ (H.normRealTailChart p) z)
  have R : H.R<‖x.2‖ := by rw [norm_original_tail_frame_symm_space_reads_native_projection];exact X
  have Rf : H.TailFloor x.2 := by rw [norm_original_tail_frame_symm_space_reads_native_projection];exact F
  have P : H.tailSweep x∈(extChartAt STModel p).source := mem_extChartAt_source p
  have J0 : IsUnit J.det :=
    isUnit_iff_ne_zero.mpr (H.norm_real_tailChart_matrix_nonsingular p z R Rf P)
  have Z : H.normRealTailChart p z∈(extChartAt STModel p).target := (extChartAt STModel p).map_source P
  obtain ⟨A,A0,H0⟩ := actualWrittenLorentz_frame H.g H.lorentz p Z
  refine ⟨A*J,by rw [Matrix.det_mul]; exact A0.mul J0,?_⟩
  have S := H.norm_real_tailChart_matrix_pull H.g H.metric_stationary p z R P
  change _=J.transpose*coordTensor H.g p (H.normRealTailChart p z)*J at S
  rw [S,H0,Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]
  rfl

theorem ClassificationInput.norm_raw_original_stationary_true_time_entry_negative
    (H:ClassificationInput (M:=M) (S:=S)) (z:SpaceTimeModel)
    (X:H.R<‖normOriginalRestDensitySpatialCL z‖) :
    H.normRealTailWrittenTensor H.g z 0 0<0 := by
  rw [H.norm_original_raw_stationary_true_pullback_matrix z X]
  exact (H.future_tail (normOriginalRestDensitySpatialCL z) X).1

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_raw_original_stationary_tensor_true_lorentz_frame
#print axioms EMClassification.ClassificationInput.norm_raw_original_stationary_true_time_entry_negative
#print axioms EMClassification.ClassificationInput.norm_raw_original_stationary_tensor_twoby_two_alternates

