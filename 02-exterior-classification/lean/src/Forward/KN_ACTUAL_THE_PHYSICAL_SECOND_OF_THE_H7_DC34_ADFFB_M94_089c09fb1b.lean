import TOD2_FORWARD_KN_ACTUAL_THE_PRESCRIBED_HORIZONTAL_SLICE_OWNS_AT_EVERY_EVENT_A_REAL_SMOOTH_LOCAL_TWO_FIELD_ELECTROVAC_GAUGE_WITH_THE_SAME_METRIC_AND_BOTH_FULL_FIELDS_AND_ALL_FOUR_POTENTIAL_ROWS_M92
import TOD2_FORWARD_KN_ACTUAL_THE_TWO_FULL_NATIVE_ROTATED_FIELDS_SATISFY_THE_ORIGINAL_PHYSICAL_FARADAY_LINEAR_COMBINATION_ON_EVERY_FOUR_TANGENT_COLUMNS_WITHOUT_ZERO_SPIN_OR_NONZERO_CHARGE_M92
import integration_tod3.StationaryActualBasicGaugeComposition
namespace EMClassification.Tod3.Recovery
open Tod4 Set Filter StationaryTransform StationaryRicci KNConverse
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

theorem kn_actual_both_real_and_imaginary_parts_of_the_same_second_EM_two_form_on_the_unintegrated_native_section_are_the_actual_shear_pulls_from_any_genuine_canonical_rotation_primitive_at_every_regular_event
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F B:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F B)
    (V:CanonicalRotationPrimitive Ω (originalU Er) B) (y:E) (hy:y∈Ω) (un:originalU Er y≠0):
    let U:=originalU Er
    let t:=Real.pi/2
    let D:=registeredAngleD U t
    let r:=V.angle t
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let M:=1+rankTerm stationTime (w y-r y)
    let Bₙ:=registeredAngleSecond U B (fun _=>w) t
    let Bᵥ:=registeredAngleSecond U B V.angle t
    readRealTwo Bₙ y=M.transpose*readRealTwo Bᵥ y*M ∧
      readImagTwo Bₙ y=M.transpose*readImagTwo Bᵥ y*M:=by
  intro U t D r w M Bₙ Bᵥ
  let W:=actualRankA stationTime (w y) (D y)
  let R:=actualRankA stationTime (r y) (D y)
  let F₀:=scaleForm (-(star (U y)/(2*U y))) (B y)
  have d:D y≠0:=by change Complex.normSq (chiAngle (U y) t)≠0;rw [kn_sZero_actual_angle_uses_U];exact (Complex.normSq_pos.mpr un).ne'
  have read:∀a:ℝ→E→V4,registeredAngleSecond U B a t y=realFrameComplexPull (actualRankA stationTime (a t y) (D y)) F₀:=by
    intro a
    rw [kn_actual_the_literal_second_registered_complex_field_at_the_horizontal_parameter_is_one_true_rank_pull_of_the_unrotated_gravitational_two_form_with_the_unique_Ernst_coefficient U B a y un]
    symm
    exact actual_pullConstant_scale _ _ _
  have raw:Bₙ y=realFrameComplexPull W F₀:=read _
  have old:Bᵥ y=realFrameComplexPull R F₀:=read _
  have sm:(∑i,stationTime i*r y i)=1-D y:=by simpa [stationTime,ite_mul] using (actual_canonical_primitive_reads Ω U B P.ernst.isOpen V y hy).1 t
  have factor:W=R*M:=by
    have h:=actual_rank_compose_basic stationTime (r y) (w y-r y) (D y) d sm
    have v:r y+(w y-r y)=w y:=by abel
    rw [v] at h
    exact h
  have real(A:FourMatrix):complexReMatrix (realFrameComplexPull A F₀)=A.transpose*complexReMatrix F₀*A:=by ext i j;exact actual_rank_complex_as_real_Pull A F₀ i j
  have imag(A:FourMatrix):complexImMatrix (realFrameComplexPull A F₀)=A.transpose*complexImMatrix F₀*A:=by ext i j;exact actual_rank_complex_as_imag_Pull A F₀ i j
  change complexReMatrix (Bₙ y)=M.transpose*complexReMatrix (Bᵥ y)*M ∧ complexImMatrix (Bₙ y)=M.transpose*complexImMatrix (Bᵥ y)*M
  rw [raw,old,real,real,imag,imag,factor,Matrix.transpose_mul]
  constructor <;> noncomm_ring

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_both_real_and_imaginary_parts_of_the_same_second_EM_two_form_on_the_unintegrated_native_section_are_the_actual_shear_pulls_from_any_genuine_canonical_rotation_primitive_at_every_regular_event
