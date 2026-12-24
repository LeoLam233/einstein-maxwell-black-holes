import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_ADM_METRIC_IS_THE_UNIT_DETERMINANT_SHEAR_OF_ITS_OWN_MEASURED_LAPSE_AND_SPATIAL_BLOCK_ON_EVERY_ROTATING_WINDOW_M40
import integration_tod3.RecoveryActualTheOriginalStaticElectricWedgeHasTheTrueSpatialMaxwellHodgeDensityForItsLogLapse
import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_INNER_LORENTZ_MAXWELL_SCALAR_OF_THE_SECOND_FIELD_IS_A_SCALED_CONTRACTION_OF_THE_OLD_NATIVE_KILLING_FIELD_WITH_NO_GRAPH_TILT_M54
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryRicci StationaryTransform ChartCovariance PairedGeometry KNConverse
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4300000

def knActualBasicRadialCovector (a:Tangent):RealFrameSlots:=Fin.cases 0 a

theorem kn_actual_the_true_dual_vector_square_of_a_four_covector_respects_a_genuine_nondegenerate_pullback
    (g G J:FourMatrix) (ug:IsUnit g.det) (uJ:IsUnit J.det) (metric:G=J.transpose*g*J)
    (b:RealFrameSlots):frameTwoEval G⁻¹ (J.transpose *ᵥ b) (J.transpose *ᵥ b)=frameTwoEval g⁻¹ b b:=by
  have uG:IsUnit G.det:=by rw [metric,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]; exact (uJ.mul ug).mul uJ
  have ii:=actualInverseMetric_congruence g G J ug uG uJ metric
  have m:J.transpose.transpose*G⁻¹*J.transpose=g⁻¹:=by simpa only [Matrix.transpose_transpose] using ii
  rw [←frameTwoEval_pull, m]

theorem kn_actual_the_section_coordinate_covector_with_zero_time_slot_is_unchanged_in_the_genuine_original_stationary_rank_pull
    (a:Tangent) (w:RealFrameSlots) (D:ℝ):
    (actualRankA stationTime w D).transpose *ᵥ knActualBasicRadialCovector a=knActualBasicRadialCovector a:=by
  funext i
  unfold actualRankA
  rw [Matrix.transpose_add,Matrix.add_mulVec,Matrix.transpose_one,Matrix.one_mulVec]
  have q:((rankTerm stationTime (fun j=>w j/D)).transpose *ᵥ knActualBasicRadialCovector a) i=0:=by
    rw [Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
    simp [Matrix.transpose_apply,rankTerm_slot,stationTime,knActualBasicRadialCovector]
  change knActualBasicRadialCovector a i+_=_
  rw [q,add_zero]

theorem kn_actual_the_measured_ADM_shear_and_the_true_spatial_inverse_compute_the_basic_radial_cotangent_square_with_its_own_unchanged_axial_read
    (h:SpinRealMatrix) (N:ℝ) (np:0<N) (uh:IsUnit h.det) (X e:Tangent):
    let J:=knActualUnitDetADMShear X
    let g:=actualRecoveryStaticBlock (N^2) h
    let G:=J.transpose*g*J
    let a:=knActualBasicRadialCovector (N • e)
    let k:=∑i:Ix3,e i*X i
    let w:=∑i:Ix3,∑j:Ix3,h⁻¹ i j*(e i*e j)
    frameTwoEval G⁻¹ a a=N^2*w-k^2:=by
  intro J g G a k w
  let b:RealFrameSlots:=Fin.cases (-(N*k)) (N • e)
  have uj:IsUnit J.det:=by rw [(kn_actual_rotating_physical_ADM_shear_has_unit_determinant_and_fixes_all_spatial_two_form_slots X 0).1];exact isUnit_one
  have ug:IsUnit g.det:=by
    change IsUnit (actualRecoveryStaticBlock (N^2) h).det
    have d:=actual_recovery_the_original_static_metric_determinant_is_minus_lapse_squared_times_its_own_spatial_volume N h
    rw [d];exact (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (pow_ne_zero _ np.ne'))).mul uh
  have read:J.transpose *ᵥ b=a:=by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · change (∑k:Ix4,J k 0*b k)=0
      rw [Fin.sum_univ_succ]
      change 1*(-(N*k))+(∑i:Ix3,X i*(N*e i))=0
      have eq:(∑i:Ix3,X i*(N*e i))=N*k:=by
        unfold k
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _=>by ring)
      rw [eq];ring
    · change (∑k:Ix4,(if k=j.succ then (1:ℝ) else 0)*b k)=_
      simp [a,b,knActualBasicRadialCovector]
  rw [←read,kn_actual_the_true_dual_vector_square_of_a_four_covector_respects_a_genuine_nondegenerate_pullback g G J ug uj rfl,
    actual_recovery_static_block_inverse (N^2) h (pow_ne_zero _ np.ne') uh]
  have pair(L:ℝ) (h':SpinRealMatrix) (v:RealFrameSlots):frameTwoEval (actualRecoveryStaticBlock L h') v v= -L*v 0*v 0+endMatrixPair h' (WithLp.toLp 2 (fun i:Ix3=>v i.succ)) (WithLp.toLp 2 (fun i:Ix3=>v i.succ)):=by
    rw [frameTwoEval_read]
    simp [actualRecoveryStaticBlock,endMatrixPair,Fin.sum_univ_succ]
    ring
  rw [pair]
  change -((N^2)⁻¹)*(-(N*k))*(-(N*k))+(∑i:Ix3,∑j:Ix3,h⁻¹ i j*(N*e i)*(N*e j))=N^2*w-k^2
  have s:(∑i:Ix3,∑j:Ix3,h⁻¹ i j*(N*e i)*(N*e j))=N^2*w:=by
    unfold w
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring))
  rw [s];field_simp [np.ne'];ring

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_section_coordinate_covector_with_zero_time_slot_is_unchanged_in_the_genuine_original_stationary_rank_pull
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_measured_ADM_shear_and_the_true_spatial_inverse_compute_the_basic_radial_cotangent_square_with_its_own_unchanged_axial_read
