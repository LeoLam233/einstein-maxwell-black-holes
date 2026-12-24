import TOD2_NORM_HARMONIC_ACTUAL_ORIGINAL_PREHARMONIC_REST_TWO_JETS_R2
import TOD2_NORM_HARMONIC_ACTUAL_RAW_STATIONARY_PHYSICAL_SIGNATURE_R4
import TOD2_NORM_HARMONIC_ACTUAL_WHOLE_ORIGINAL_AND_REST_STATIONARITY_R2

/-! Exact signatures, time column and smoothness of the actual
constant rest-frame Maxwell and metric tensors. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open EMClassification.Tod3.ChartCovariance EMClassification.Tod3.RestHarmonic
open scoped Manifold ContDiff Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem norm_actual_rest_affine_inverse_chartJacobian_unit
    (a:ℝ) (a0:0<a) (m:SpaceModel) (z:SpaceTimeModel) :
    IsUnit (actualChartJacobian (normOriginalRestActualFourFrame a a0 m).symm z).det := by
  rw [norm_original_rest_four_inverse_jacobian_is_constant,fluxTransferMatrix_det]
  exact (normOriginalRestActualFourFrame a a0 m).symm.toLinearEquiv.isUnit_det'

theorem ClassificationInput.norm_actual_preharmonic_time_entry_negative
    (H:ClassificationInput (M:=M) (S:=S)) (a:ℝ) (a0:0<a) (m:SpaceModel) (z:SpaceTimeModel)
    (X:H.R<‖normOriginalRestDensitySpatialCL ((normOriginalRestActualFourFrame a a0 m).symm z)‖) :
    H.normActualSamePhysicalPreharmonicRestMetric a a0 m z 0 0<0 := by
  let C:=normOriginalRestActualFourFrame a a0 m
  let g:Cov2:=H.normRealTailWrittenTensor H.g
  change ((actualChartJacobian C.symm z).transpose*g (C.symm z)*actualChartJacobian C.symm z) 0 0<0
  rw [norm_original_rest_four_inverse_jacobian_is_constant,fluxTransferMatrix_pair]
  change chartB g (C.symm z) (C.symm (eAxis 0)) (C.symm (eAxis 0))<0
  rw [norm_original_rest_four_coefficients_are_true_time_scale]
  simp only [map_smul,_root_.smul_apply,smul_eq_mul,chartB_axes]
  have G := H.norm_raw_original_stationary_true_time_entry_negative (C.symm z) X
  exact mul_neg_of_pos_of_neg (inv_pos.mpr a0) (mul_neg_of_pos_of_neg (inv_pos.mpr a0) G)

theorem ClassificationInput.norm_actual_preharmonic_frame_is_same_Lorentz
    (H:ClassificationInput (M:=M) (S:=S)) (a:ℝ) (a0:0<a) (m:SpaceModel) (x:SpaceTimeModel)
    (X:H.R<‖normOriginalRestDensitySpatialCL ((normOriginalRestActualFourFrame a a0 m).symm x)‖)
    (F:H.TailFloor (normOriginalRestDensitySpatialCL ((normOriginalRestActualFourFrame a a0 m).symm x))) :
    ∃ A:FourMatrix,IsUnit A.det∧H.normActualSamePhysicalPreharmonicRestMetric a a0 m x=A.transpose*ηLorentzFour*A := by
  let C:=normOriginalRestActualFourFrame a a0 m
  let J:=actualChartJacobian C.symm x
  obtain ⟨A,A0,G⟩ := H.norm_raw_original_stationary_tensor_true_lorentz_frame (C.symm x) X F
  have J0 := norm_actual_rest_affine_inverse_chartJacobian_unit a a0 m x
  refine ⟨A*J,by rw [Matrix.det_mul]; exact A0.mul J0,?_⟩
  let g:Cov2:=H.normRealTailWrittenTensor H.g
  have G' : g (C.symm x)=A.transpose*ηLorentzFour*A := G
  change J.transpose*g (C.symm x)*J=_
  rw [G',Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

theorem ClassificationInput.norm_actual_original_same_preharmonic_fields_smooth
    (H:ClassificationInput (M:=M) (S:=S)) (a:ℝ) (a0:0<a) (m:SpaceModel)
    (Q:MetricField M) (QS:SmoothTwoTensor Q) (QT:StationaryTensor H.flow Q) (i j:Ix4) :
    let C:=normOriginalRestActualFourFrame a a0 m
    ContDiffOn ℝ ∞ (fun x=>actualCoordinatePull C.symm (H.normRealTailWrittenTensor Q) x i j)
      {z:SpaceTimeModel|H.R<‖normOriginalRestDensitySpatialCL (C.symm z)‖} := by
  intro C
  let O:={z:SpaceTimeModel|H.R<‖normOriginalRestDensitySpatialCL z‖}
  let V:=C.symm ⁻¹' O
  have Oo : IsOpen O := isOpen_lt continuous_const normOriginalRestDensitySpatialCL.continuous.norm
  have Vo : IsOpen V := Oo.preimage C.symm.continuous
  have GS (i j:Ix4) : ContDiffOn ℝ ∞ (fun z=>H.normRealTailWrittenTensor Q z i j) O :=
    fun z Z=>(H.norm_real_original_tail_written_same_tensor_smooth Q QS QT z Z i j).contDiffWithinAt
  exact rest_actual_coordinate_pull_written_smooth _ C.symm V O Vo
    C.symm.toContinuousLinearMap.contDiff.contDiffOn (fun _ X=>X) GS i j

end
end EMClassification
#print axioms EMClassification.norm_actual_rest_affine_inverse_chartJacobian_unit
#print axioms EMClassification.ClassificationInput.norm_actual_preharmonic_time_entry_negative
#print axioms EMClassification.ClassificationInput.norm_actual_preharmonic_frame_is_same_Lorentz
#print axioms EMClassification.ClassificationInput.norm_actual_original_same_preharmonic_fields_smooth

