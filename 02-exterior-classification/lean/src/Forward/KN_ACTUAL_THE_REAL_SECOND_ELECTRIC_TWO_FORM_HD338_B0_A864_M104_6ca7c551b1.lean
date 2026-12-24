import TOD2_FORWARD_KN_ACTUAL_THE_ORIENTED_HORIZONTAL_MAGNETIC_CURVATURE_VECTOR_IN_ANY_GENUINE_ADAPTED_NORMAL_FRAME_IS_EXACTLY_B2_PLUS_Q_OVER_ITS_OWN_MASS_ON_THE_SAME_ELECTROVAC_SOURCE_ROOM_M101
import TOD2_FORWARD_KN_ACTUAL_THE_ORIENTED_CURL_READ_BY_THE_PREFERRED_POSITIVE_SPIN_FRAME_IS_THE_NATIVE_REAL_SPATIAL_CURVATURE_DENSITY_OF_THE_SAME_HORIZONTAL_SECTION_WITHOUT_A_TRIVALIZATION_INPUT_M94
import TOD2_FORWARD_KN_ACTUAL_THE_UNIQUE_NATIVE_POSITIVE_TRIANGULAR_SPIN_FRAME_OF_THE_REAL_SECTION_AND_THE_TRUE_GRAPH_NORMAL_FORM_A_SINGLE_FUTURE_HOD_HD641CF5D48_M94
import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_ZERO_SPIN_GAUSS_FRAME_ON_THE_HORIZONTAL_CUT_ITSELF_PAYS_POSITIVITY_OF_EVERY_SPATIAL_DIRECTION_WITHOUT_ANOTHER_SECTION_METRIC_OR_A_SEPARATE_POSITIVITY_INPUT_M88
namespace EMClassification.Tod3.Recovery
open Tod4 RestHarmonic SwitchedFlux SpinClifford SpinEnd PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse
open scoped Topology Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000

theorem kn_actual_the_true_electric_vector_of_a_genuine_selfdual_second_Maxwell_field_in_the_preferred_physical_tetrad_is_exactly_the_same_native_oriented_spatial_flux_density_before_rigidity
    (G:Cov2) (Z:SpaceTimeModel→Two) (x:SpaceTimeModel) (J:FourMatrix) (lor:(G x).det<0) (plus:0<J.det)
    (gram:ηLorentzFour=J.transpose*G x*J) (time:∀i:Ix3,J 0 i.succ=0)
    (alt:skew (Z x)) (dual:physicalPointDual (G x) (readRealTwo Z x) 1=readImagTwo Z x)
    (ori:0<(actualRecoveryNativeSpatialFrameBlock J).det):
    let h:=restMassPhysicalSpatialBlock G x
    let L:=actualRecoveryNativeSpatialFrameBlock J
    L *ᵥ actualPairElectricWritten (readRealTwo Z) x J=
      horizontalCurvatureDensityRead (Real.sqrt h.det) (fun i j:Ix3=>readImagTwo Z x i.succ j.succ):=by
  intro h L
  let B:SpinRealMatrix:=fun i j=>readImagTwo Z x i.succ j.succ
  let E₂:=actualPairElectricWritten (readRealTwo Z) x J
  have js:0<(1:ℝ)*J.det:=by simpa only [one_mul] using plus
  obtain ⟨orth,_⟩:=kn_actual_the_genuine_horizontal_four_frame_already_makes_the_true_spatial_metric_positive_in_every_direction_with_no_extra_normalization_hypothesis G x J 1 gram js time
  have jd:=congrArg Matrix.det orth
  change (L.transpose*h*L).det=(1:SpinRealMatrix).det at jd
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at jd
  have hd:0<h.det:=by
    by_contra! neg
    have bad:=mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ori.le neg) ori.le
    linarith only [jd,bad]
  have sk(i j:Ix3):B i j= -B j i:=by
    simpa only [B,readImagTwo,Complex.neg_im] using congrArg Complex.im (alt i.succ j.succ)
  have sr(i j:Ix4):readRealTwo Z x i j= -readRealTwo Z x j i:=by
    simpa only [readRealTwo,Complex.neg_re] using congrArg Complex.re (alt i j)
  have evals:=actualNormalFrame_reads_spatial_Maxwell (G x) (readRealTwo Z x) J 1 (Or.inl rfl) lor js gram sr
  have gamma:L.transpose*B*L=horizontalCurvatureMatrix E₂:=by
    ext i j
    have blk:=kn_actual_the_true_spatial_block_of_an_arbitrary_four_tensor_in_any_adapted_frame_is_the_spatial_congruence_even_for_nonsymmetric_and_nonstationary_input_tensors J (readImagTwo Z x) time i j
    have z:=(evals i j).2
    rw [dual] at z
    exact blk.symm.trans z
  have row:actualRecoveryNativeCurvatureInTrueFrame B J=E₂:=by
    change horizontalCurvatureDensityRead 1 (L.transpose*B*L)=E₂
    rw [gamma]
    funext i
    fin_cases i <;> simp [horizontalCurvatureDensityRead,horizontalCyclicFirst,horizontalCyclicSecond,horizontalCurvatureMatrix]
  rw [show actualPairElectricWritten (readRealTwo Z) x J=actualRecoveryNativeCurvatureInTrueFrame B J from row.symm]
  exact kn_actual_every_genuine_positive_spatial_orthonormal_frame_pushes_its_measured_curvature_back_to_the_true_same_spatial_curl_divided_by_the_actual_horizontal_metric_density h B J hd sk orth ori

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_electric_vector_of_a_genuine_selfdual_second_Maxwell_field_in_the_preferred_physical_tetrad_is_exactly_the_same_native_oriented_spatial_flux_density_before_rigidity
