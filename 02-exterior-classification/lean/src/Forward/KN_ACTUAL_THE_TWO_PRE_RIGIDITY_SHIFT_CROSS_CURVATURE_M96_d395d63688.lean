import TOD2_FORWARD_KN_ACTUAL_THE_PRE_RIGIDITY_HORIZONTAL_SHAPE_DIFFERS_BY_THE_TRACEFREE_HALF_SYMMETRIC_SHIFT_CURL_PRICE_AND_THE_GENUINE_ZERO_FEE_FIRST_REMOVES_C_BEFORE_READING_THE_ORIGINAL_SLICE_SHAPE_M96
import integration_tod3.PairedFluxActualShiftedKillingNormalRows
namespace EMClassification.Tod3.Recovery
open Tod4 PairedGeometry SpinEnd SwitchedFlux
open scoped BigOperators
noncomputable section
set_option autoImplicit false

theorem kn_actual_the_true_half_symmetric_shape_correction_applied_to_the_same_shift_is_the_shift_square_times_its_oriented_curvature_cross_over_twice_the_lapse
    (N:ℝ) (X c:V3) :
    matrixAt (knActualHalfSymmetricShiftCrossCurvaturePrice N X c) X=(sq3 X/(2*N)) • cross3 X c:=by
  let Z:=cross3 X c
  have orth:dot3 X Z=0:=by simp [Z,dot3,cross3];ring
  funext i
  change (∑k:Ix3,(X i*Z k+X k*Z i)/(2*N)*X k)=sq3 X/(2*N)*Z i
  calc
    _=(X i*dot3 X Z+sq3 X*Z i)/(2*N):=by
      simp only [Fin.sum_univ_three,dot3,sq3]
      ring
    _=_:=by rw [orth];ring

theorem kn_actual_the_native_true_stationary_lapse_gradient_in_its_same_spatial_orthonormal_frame_uses_the_corrected_horizontal_second_form_and_pays_exactly_the_required_negative_half_lapse_shift_curl_term_before_zero_cost
    (N g₀ p b a j:ℝ) (X c E B E₁ B₁ dn rG rV:V3) (Ks Kh:M3) (np:0<N)
    (metric:g₀=sq3 X-N^2)
    (shape:∀i k,Ks i k=Kh i k+knActualHalfSymmetricShiftCrossCurvaturePrice N X c i k)
    (cov:∀i,rG i=rV i-g₀*(cross3 X c) i/N)
    (unit:∀i,dn i= -rG i/2-matrixAt Ks X i)
    (maxwell:∀i,rV i/2= -p*E i+b*B i+a*E₁ i+j*B₁ i):
    dn=p • E-matrixAt Kh X-b • B-pRaw a j E₁ B₁-(N/2) • cross3 X c:=by
  let Z:=cross3 X c
  have hx(i:Ix3):matrixAt Ks X i=matrixAt Kh X i+sq3 X/(2*N)*Z i:=by
    have h:=congrFun (kn_actual_the_true_half_symmetric_shape_correction_applied_to_the_same_shift_is_the_shift_square_times_its_oriented_curvature_cross_over_twice_the_lapse N X c) i
    change (∑k:Ix3,knActualHalfSymmetricShiftCrossCurvaturePrice N X c i k*X k)=sq3 X/(2*N)*Z i at h
    unfold matrixAt
    simp_rw [shape,add_mul]
    rw [Finset.sum_add_distrib,h]
  funext i
  change dn i=p*E i-matrixAt Kh X i-b*B i-(a*E₁ i+j*B₁ i)-(N/2)*Z i
  rw [unit,cov,hx,metric]
  change -(rV i-(sq3 X-N^2)*Z i/N)/2-(matrixAt Kh X i+sq3 X/(2*N)*Z i)=_
  calc
    _= -(rV i/2)-matrixAt Kh X i-(N/2)*Z i:=by field_simp [np.ne'];ring
    _=_:=by rw [maxwell];ring

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_native_true_stationary_lapse_gradient_in_its_same_spatial_orthonormal_frame_uses_the_corrected_horizontal_second_form_and_pays_exactly_the_required_negative_half_lapse_shift_curl_term_before_zero_cost
