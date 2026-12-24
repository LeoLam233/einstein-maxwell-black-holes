import TOD2_FORWARD_KN_ACTUAL_THE_UNIQUE_NATIVE_POSITIVE_TRIANGULAR_SPIN_FRAME_OF_THE_REAL_SECTION_AND_THE_TRUE_GRAPH_NORMAL_FORM_A_SINGLE_FUTURE_HOD_HD641CF5D48_M94
import TOD2_FORWARD_KN_ACTUAL_THE_ORIENTED_HORIZONTAL_MAGNETIC_CURVATURE_VECTOR_IN_ANY_GENUINE_ADAPTED_NORMAL_FRAME_IS_EXACTLY_B2_PLUS_Q_OVER_ITS_OWN_MASS_ON_THE_SAME_ELECTROVAC_SOURCE_ROOM_M101
import TOD2_FORWARD_KN_ACTUAL_THE_PRE_RIGIDITY_HORIZONTAL_SHAPE_DIFFERS_BY_THE_TRACEFREE_HALF_SYMMETRIC_SHIFT_CURL_PRICE_AND_THE_GENUINE_ZERO_FEE_FIRST_REMOVES_C_BEFORE_READING_THE_ORIGINAL_SLICE_SHAPE_M96
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_MAXIMAL_SECTION_AND_SIGNED_ADM_ERNST_ALREADY_PAY_STRICT_BOCHNER_MASS_AND_THE_PROJECTIVE_L_ON_THE_ENTIRE_DOC_BEFORE_THE_HORIZONTAL_MEASUREMENT_M90
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 KNConverse RestHarmonic SpinClifford PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5850000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

open EMClassification.PairedFlux SpinEnd SwitchedFlux KNConverse

theorem kn_actual_a_spacelike_true_horizontal_graph_with_its_own_lapse_contact_bound_produces_the_original_Dirac_bulk_slot_from_only_its_one_Ernst_source_including_the_corrected_shape_both_Maxwell_vectors_and_the_true_vertically_measured_curvature
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F Hc:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F Hc)
    (safe:∀z∈Ω,0<1+g z 0 0) (y:E) (hy:y∈Ω):
    let U:=originalU Er
    let t:=Real.pi/2
    let D:=registeredAngleD U t
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let W:=fun _:ℝ=>w
    let G:=registeredAngleMetric g U W t
    let A:=readRealTwo (registeredAngleFirst U Φ F Hc W t)
    let B:=readRealTwo (registeredAngleSecond U Hc W t)
    let C:=actualRecoveryPrescribedNativeSpatialCurvature w U Hc
    let V₁:=fun z=>Φ z/U z
    let V₂:=knActualOriginalReducedSecondPotential Er
    let m:=(1+g y 0 0)/(2*D y)
    (∀v:Ix3→ℝ,v≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G y) v) →
    restMassTrueGraphLapse G y≤m →
    ∃S:ActualPairSlot,S.m=m ∧
      S.E₁=actualPairElectricWritten A y (knActualNativeHorizontalSpinTetrad G y) ∧
      S.B₁=actualPairMagneticWritten G A y (knActualNativeHorizontalSpinTetrad G y) 1 ∧
      S.magnetic=actualPairMagneticWritten G B y (knActualNativeHorizontalSpinTetrad G y) 1 ∧
      S.c=actualRecoveryNativeCurvatureInTrueFrame (C y) (knActualNativeHorizontalSpinTetrad G y) ∧
      S.K₂=matrixSq (knActualOrthonormalCorrectedHorizontalShapeInTrueFrame G C (knActualNativeHorizontalSpinTetrad G y) y) ∧ knActualPairedSlotReadsItsOriginalHorizontalShapeBeforeCurvatureVanishes S G A B C 1 V₁ V₂ y ∧
      (defectQuadratic S=0 → knActualFullyMeasuredPhysicalGaussAt G A B C 1 V₁ V₂ y):=by
  intro U t D w W G A B C V₁ V₂ m pos contact
  let N:=restMassTrueGraphLapse G y
  let h:=restMassPhysicalSpatialBlock G y
  let X:=actualRecoveryTrueProductShift G y
  let a:=(V₁ y).re
  let j:=(V₁ y).im
  let p:= -(V₂ y).re
  let b:=(V₂ y).im
  obtain ⟨conn,lor,sy,_,_⟩:=kn_actual_the_canonical_full_Levi_Civita_and_every_original_native_primitive_component_are_computed_from_the_true_old_rotating_chart Ω g Er Φ F Hc P safe y hy pos
  let J:=knActualNativeHorizontalSpinTetrad G y
  obtain ⟨np,det,gram,horiz,normJ,_⟩:=kn_actual_the_preferred_triangular_spin_frame_of_the_true_horizontal_metric_is_the_whole_spatial_part_of_an_explicit_original_oriented_normal_tetrad_without_any_further_normalization_or_pointwise_choice G y conn lor sy pos
  have ori:0<1*J.det:=by simpa only [one_mul] using det
  let L:=actualRecoveryNativeSpatialFrameBlock J
  let v:=L⁻¹ *ᵥ X.ofLp
  have lu:=actual_recovery_a_genuine_adapted_frame_restricts_to_an_invertible_spatial_coframe J 1 ori horiz
  have gg:=(kn_actual_the_genuine_horizontal_four_frame_already_makes_the_true_spatial_metric_positive_in_every_direction_with_no_extra_normalization_hypothesis G y J 1 gram ori horiz).1
  have read:L *ᵥ v=X.ofLp:=by change L *ᵥ (L⁻¹ *ᵥ X.ofLp)=X.ofLp;rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ lu,Matrix.one_mulVec]
  have jv:L.transpose *ᵥ (h *ᵥ (L *ᵥ v))=v:=by rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,gg,Matrix.one_mulVec]
  have comm(l r:Tangent):dot3 l r=dot3 r l:=by simp only [dot3];ring
  have price:endMatrixPair h X X=sq3 v:=by
    calc
      _=spinPhysicalQuadratic h X.ofLp:=by unfold endMatrixPair spinPhysicalQuadratic;exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring))
      _=sq3 v:=by rw [SpinEnd.actual_spin_physical_quadratic_reads_dot_mulVec,←read,comm,←SpinEnd.actual_spin_transpose_pairing_mulVec,jv];rfl
  have book:=(kn_actual_genuine_regular_Ernst_chart_identifies_the_length_of_the_original_shift_and_both_rotating_scalar_balances_without_an_external_norm_registration Ω g Er Φ F Hc P safe y hy pos).2.2
  have hq:Complex.normSq (V₁ y)=a^2+j^2:=by change _=(V₁ y).re^2+(V₁ y).im^2;rw [Complex.normSq_apply];ring
  change endMatrixPair h X X+b^2+Complex.normSq (V₁ y)+(p^2-N^2)=1 at book
  rw [price,hq] at book
  have iv:sq3 v+b^2=1+N^2-p^2-(a^2+j^2):=by linarith only [book]
  have un:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F Hc P y hy (safe y hy)
  have dn:D y=Complex.normSq (U y):=by change Complex.normSq (chiAngle (U y) t)=_;rw [kn_sZero_actual_angle_uses_U]
  have posD:0<D y:=dn.symm ▸ Complex.normSq_pos.mpr un
  have mp:0<m:=div_pos (safe y hy) (mul_pos (by norm_num) posD)
  have pot:V₂ y= -(1-U y)/U y:=by
    change -(sinAngle (Real.pi/2))*(1-U y)/chiAngle (U y) (Real.pi/2)=_
    rw [kn_sZero_actual_angle_uses_U,show sinAngle (Real.pi/2)=1 by simp [sinAngle],neg_one_mul]
  have mass:m=p+1-(a^2+j^2)/2:=by
    have algebra:=kn_actual_the_same_complex_reciprocal_ernst_and_the_two_rotated_potential_rows_pay_the_full_Bochner_mass_identity (U y) (Φ y) 1 un (by simp)
    rw [one_mul] at algebra
    have fr:=P.fErnst y hy
    rw [actual_norm_stationTime_is_coordinate] at fr
    apply (div_eq_iff (mul_ne_zero (by norm_num) posD.ne')).mpr
    rw [←hq]
    change 1+g y 0 0= (-(V₂ y).re+1-Complex.normSq (Φ y/U y)/2)*(2*D y)
    rw [pot,dn]
    linarith only [algebra,fr]
  have rq:writtenAngleQFirst (U y) (Φ y) t=V₁ y:=by
    change sinAngle t*Φ y/chiAngle (U y) t=_
    rw [kn_sZero_actual_angle_uses_U,show sinAngle t=1 by simp [t,sinAngle],one_mul]
  have ov:0<J.det:=by simpa only [one_mul] using ori
  let c:=actualRecoveryNativeCurvatureInTrueFrame (C y) J
  let E₁:=actualPairElectricWritten A y J
  let B₁:=actualPairMagneticWritten G A y J 1
  let B₂:=actualPairMagneticWritten G B y J 1
  have act:=kn_actual_an_original_Hodge_positive_source_room_pays_B2_plus_Q_equals_m_times_c_on_every_true_orthonormal_horizontal_frame_for_its_own_square_metric_both_original_projective_fields_and_all_curl_components Ω g Er Φ F Hc P y hy (safe y hy) J ov gram horiz
  change B₂+qRaw (writtenAngleQFirst (U y) (Φ y) t).re (writtenAngleQFirst (U y) (Φ y) t).im E₁ B₁=m • c at act
  rw [rq] at act
  let K:=knActualOrthonormalCorrectedHorizontalShapeInTrueFrame G C J y
  let S:=actualPairedSlotOfSameFields K v c E₁ B₁ B₂ a j p N m b np.le contact mp mass iv act
  have d:knActualPairedSlotReadsItsOriginalHorizontalShapeBeforeCurvatureVanishes S G A B C 1 V₁ V₂ y:=
    ⟨rfl,rfl,rfl,rfl,J,gram,ori,horiz,normJ,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨S,rfl,rfl,rfl,rfl,rfl,rfl,d,fun zero=>?_⟩
  exact kn_actual_the_same_measured_Dirac_defect_on_one_true_horizontal_cut_already_supplies_the_full_nonstatic_Gauss_equality_in_its_original_Lorentz_frame_with_no_second_mass_comparison_or_spatial_W_registration Ω g Er Φ F Hc P safe y hy 1 (Or.inl rfl) S zero (kn_actual_the_one_true_spin_cost_first_forces_the_same_curvature_to_vanish_then_the_measured_horizontal_shape_is_the_true_ordinary_slice_shape_in_the_identical_frame S G A B C 1 V₁ V₂ y d zero)

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_spacelike_true_horizontal_graph_with_its_own_lapse_contact_bound_produces_the_original_Dirac_bulk_slot_from_only_its_one_Ernst_source_including_the_corrected_shape_both_Maxwell_vectors_and_the_true_vertically_measured_curvature
