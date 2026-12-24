import TOD2_FORWARD_KN_ACTUAL_ONE_REAL_ORIGINAL_ERNST_SOURCE_PAYS_THE_SAME_PAIRED_DIRAC_ELECTRIC_FIELD_ITS_CLOSED_CURVATURE_AND_THEIR_TWO_NATIVE_DIVE_H59F45D1140_M105
import TOD2_FORWARD_KN_ACTUAL_THE_REAL_RAISED_HORIZONTAL_CURVATURE_APPLIED_TO_THE_TRUE_SHIFT_IS_THE_SPIN_FRAME_IMAGE_OF_THE_VERY_SAME_DIRAC_CROSS_PRO_H634AFF7292_M104
import TOD2_FORWARD_KN_ACTUAL_ON_ANY_GENUINE_HORIZONTAL_SECTION_WITH_ITS_ORIGINAL_CONTACT_BOUND_ALL_ORIGINAL_MAXWELL_AND_CURVATURE_AND_SHAPE_SLOTS_OF_THE_DIRAC_BULK_ARE_CONSTRUCTED_BEFORE_RIGIDITY_M101
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_SPACELIKE_HORIZONTAL_GRAPH_HAS_THE_FULL_NONSTATIC_LAPSE_GRADIENT_IN_ITS_GENUINE_PAIRED_DIRAC_BULK_SLOT_BEF_HD3C9950E42_M107
import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_SECOND_MAXWELL_CONTRACTION_SUPPLIES_ALL_ORIGINAL_HORIZONTAL_DP_AND_DB_ROWS_IN_THE_PREFERRED_FUTURE_TRIAD_BEFOR_H5802B0A33F_M97
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry SwitchedFlux StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse
open EMClassification.PairedFlux
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4900000
local notation "E" => SpaceTimeModel

theorem kn_actual_one_true_positive_horizontal_section_and_its_own_original_contact_bound_yield_one_identical_paired_Dirac_Gauss_slot_with_all_four_EM_vectors_and_both_intrinsic_potential_and_lapse_first_rows_in_the_same_spatial_frame_before_any_zero_or_spin_conclusion
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (safe:∀y∈Ω,0<1+g y 0 0) (τ:ℝ) (x:SpaceModel) (hx:restTimeWrittenSlice τ x∈Ω):
    let U:=originalU Er
    let t:=Real.pi/2
    let D:=registeredAngleD U t
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let W:=fun _:ℝ=>w
    let G:=registeredAngleMetric g U W t
    let F₁:=readRealTwo (registeredAngleFirst U Φ F H W t)
    let Z:=registeredAngleSecond U H W t
    let F₂:=readRealTwo Z
    let C:=actualRecoveryPrescribedNativeSpatialCurvature w U H
    let σ:=restTimeWrittenSlice τ
    let y:=σ x
    let h:SpatialCov2:=fun q=>restMassPhysicalSpatialBlock G (σ q)
    let N:=restMassTrueGraphLapse G y
    let m:=(1+g y 0 0)/(2*D y)
    let E₂:=fun q=>horizontalCurvatureDensityRead (actualHorizontalChartDensity h q) (fun i j:Ix3=>readImagTwo Z (σ q) i.succ j.succ)
    let c:=fun q=>horizontalCurvatureDensityRead (actualHorizontalChartDensity h q) (C (σ q))
    let b:=fun q=>(knActualOriginalReducedSecondPotential Er (σ q)).im
    let J:=knActualNativeHorizontalSpinTetrad G y
    let L:=actualRecoveryNativeSpatialFrameBlock J
    let Ef:=actualPairElectricWritten F₂ y J
    let X₀:=actualRecoveryTrueProductShift G y
    let v:=L⁻¹ *ᵥ X₀.ofLp
    let db:=L.transpose *ᵥ actualNativeScalarAxisDifferential b x
    let Ec:=fun q=>E₂ q-(b q/2) • c q
    (∀u:Tangent,u≠0→0<spinPhysicalQuadratic (h x) u) → N≤m →
    ∃S:ActualPairSlot,S.E₁=actualPairElectricWritten F₁ y J ∧ S.B₁=actualPairMagneticWritten G F₁ y J 1 ∧
      S.magnetic=actualPairMagneticWritten G F₂ y J 1 ∧ S.c=actualRecoveryNativeCurvatureInTrueFrame (C y) J ∧ S.m=m ∧ S.n=N ∧ S.K₂=matrixSq (knActualOrthonormalCorrectedHorizontalShapeInTrueFrame G C J y) ∧
      knActualPairedSlotReadsItsOriginalHorizontalShapeBeforeCurvatureVanishes S G F₁ F₂ C 1 (fun z=>Φ z/U z) (knActualOriginalReducedSecondPotential Er) y ∧
      L *ᵥ EStar S Ef (b x)=Ec x ∧ L *ᵥ cross3 v S.c=(h x)⁻¹ *ᵥ (C y *ᵥ X₀.ofLp) ∧
      sq3 v+(b x)^2=S.W₀ ∧ db=(-S.n) • S.magnetic-cross3 v Ef ∧
      actualHorizontalIntrinsicDivergence h E₂ x=dot3 S.c db ∧ actualHorizontalIntrinsicDivergence h c x=0 ∧
      (actualHorizontalIntrinsicDivergence h Ec x=actualHorizontalIntrinsicDivergence h E₂ x-
        (dot3 db S.c+b x*actualHorizontalIntrinsicDivergence h c x)/2) ∧
      ((fun i:Ix3=>fderiv ℝ (fun y=> -(knActualOriginalReducedSecondPotential Er y).re) y (WithLp.toLp 2 (J *ᵥ frameUnit i.succ)))=
        S.n • Ef-cross3 v S.magnetic) ∧
      (fun i:Ix3=>fderiv ℝ (restMassTrueGraphLapse G) y (WithLp.toLp 2 (J *ᵥ frameUnit i.succ)))=
        S.p • Ef-matrixAt (knActualOrthonormalCorrectedHorizontalShapeInTrueFrame G C J y) v-b x • S.magnetic-
          pRaw S.a S.j S.E₁ S.B₁-(S.n/2) • cross3 v S.c:=by
  intro U t D w W G F₁ Z F₂ C σ y h N m E₂ c b J L Ef X₀ v db Ec pos contact
  obtain ⟨S,sm,sE₁,sB₁,sB,sC,sK,slot,_⟩:=kn_actual_a_spacelike_true_horizontal_graph_with_its_own_lapse_contact_bound_produces_the_original_Dirac_bulk_slot_from_only_its_one_Ernst_source_including_the_corrected_shape_both_Maxwell_vectors_and_the_true_vertically_measured_curvature Ω g Er Φ F H P safe y hx pos contact
  obtain ⟨conn,lor,sy,_,_⟩:=kn_actual_the_canonical_full_Levi_Civita_and_every_original_native_primitive_component_are_computed_from_the_true_old_rotating_chart Ω g Er Φ F H P safe y hx pos
  obtain ⟨_,det,gram,horiz,_,_⟩:=kn_actual_the_preferred_triangular_spin_frame_of_the_true_horizontal_metric_is_the_whole_spatial_part_of_an_explicit_original_oriented_normal_tetrad_without_any_further_normalization_or_pointwise_choice G y conn lor sy pos
  have ori:0<1*J.det:=by simpa only [one_mul] using det
  have lu:=actual_recovery_a_genuine_adapted_frame_restricts_to_an_invertible_spatial_coframe J 1 ori horiz
  have gg:=(kn_actual_the_genuine_horizontal_four_frame_already_makes_the_true_spatial_metric_positive_in_every_direction_with_no_extra_normalization_hypothesis G y J 1 gram ori horiz).1
  have hd:0<(h x).det:=(rest_mass_actual_spacelike_written_block_has_adapted_frame G y conn lor sy pos).1
  have zr:=kn_actual_a_genuine_spatial_orthonormal_Gauss_frame_pushes_X_cross_c_to_exactly_the_original_metric_dual_of_the_true_curvature_two_form_contracted_with_the_same_stationary_shift (h x) (C y) J X₀.ofLp (isUnit_iff_ne_zero.mpr hd.ne') (actual_recovery_the_native_prescribed_spatial_curvature_is_skew Ω g Er Φ F H P w y hx) gg lu
  obtain ⟨_,_,el,dbf,de,dc,es⟩:=kn_actual_one_true_original_spacelike_clock_section_pays_the_literal_native_current_of_its_own_paired_electric_slot_and_the_divergences_and_magnetic_gradient_in_the_same_preferred_spin_frame_before_rigidity Ω g Er Φ F H P safe τ x hx pos
  have comm(l r:Tangent):dot3 l r=dot3 r l:=by simp only [dot3];ring
  have read:L *ᵥ v=X₀.ofLp:=by change L *ᵥ (L⁻¹ *ᵥ X₀.ofLp)=X₀.ofLp;rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ lu,Matrix.one_mulVec]
  have jv:L.transpose *ᵥ ((h x) *ᵥ (L *ᵥ v))=v:=by rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,gg,Matrix.one_mulVec]
  have price:endMatrixPair (h x) X₀ X₀=sq3 v:=by
    calc
      _=spinPhysicalQuadratic (h x) X₀.ofLp:=by unfold endMatrixPair spinPhysicalQuadratic;exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring))
      _=sq3 v:=by rw [actual_spin_physical_quadratic_reads_dot_mulVec,←read,comm,←actual_spin_transpose_pairing_mulVec,jv];rfl
  have unitRead:=slot
  obtain ⟨sn,sa,sj,sp,_⟩:=unitRead
  have book:=(kn_actual_genuine_regular_Ernst_chart_identifies_the_length_of_the_original_shift_and_both_rotating_scalar_balances_without_an_external_norm_registration Ω g Er Φ F H P safe y hx pos).2.2
  change endMatrixPair (h x) X₀ X₀+(b x)^2+Complex.normSq (Φ y/U y)+((-(knActualOriginalReducedSecondPotential Er y).re)^2-N^2)=1 at book
  rw [price,Complex.normSq_apply] at book
  have mix:sq3 v+(b x)^2=S.W₀:=by
    rw [S.W_exact,sn,sa,sj,sp]
    nlinarith only [book]
  refine ⟨S,sE₁,sB₁,sB,sC,sm,sn,sK,slot,?_,?_,mix,?_,?_,dc,?_,?_,?_⟩
  · change L *ᵥ (Ef-(b x/2) • S.c)=Ec x
    rw [sC];exact el
  · rw [sC];exact zr
  · rw [sn,sB];exact dbf
  · rw [sC];exact de
  · change actualHorizontalIntrinsicDivergence h (fun q=>E₂ q-(b q/2) • c q) x=_
    rw [sC,dc,mul_zero,add_zero,es,de,comm db]
    ring
  · have hh:=kn_actual_the_second_true_potential_in_its_original_positive_horizontal_room_has_its_two_intrinsic_three_direction_rows_dp_and_db_from_the_full_Maxwell_and_dual_in_the_preferred_spin_frame_without_any_cost_or_curl_hypothesis Ω g Er Φ F H P safe y hx pos
    rw [sn,sB]
    funext i
    exact (hh i).1
  · have du:=kn_actual_at_every_original_spacelike_horizontal_event_the_true_lapse_differential_is_the_signed_two_field_Killing_row_minus_the_genuine_corrected_shape_on_the_same_shift_and_minus_one_half_lapse_times_the_true_shift_curvature_cross Ω g Er Φ F H P safe y hx pos
    have un:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F H P y hx (safe y hx)
    have p₁:writtenAngleQFirst (U y) (Φ y) t=Φ y/U y:=by simp [t,writtenAngleQFirst,sinAngle,kn_sZero_actual_angle_uses_U]
    have p₂:writtenAngleQSecond (U y) t=knActualOriginalReducedSecondPotential Er y:=by
      change 1-(1+cosAngle t)/chiAngle (U y) t= -(sinAngle t)*(1-U y)/chiAngle (U y) t
      rw [show cosAngle t=0 by simp [t,cosAngle],show sinAngle t=1 by simp [t,sinAngle],kn_sZero_actual_angle_uses_U]
      have nz:U y≠0:=un
      field_simp [nz]
      ring
    change (fun i:Ix3=>fderiv ℝ (restMassTrueGraphLapse G) y (WithLp.toLp 2 (J *ᵥ frameUnit i.succ)))=
        (-(writtenAngleQSecond (U y) t).re) • Ef-matrixAt (knActualOrthonormalCorrectedHorizontalShapeInTrueFrame G C J y) v-
        (writtenAngleQSecond (U y) t).im • actualPairMagneticWritten G F₂ y J 1-
        pRaw (writtenAngleQFirst (U y) (Φ y) t).re (writtenAngleQFirst (U y) (Φ y) t).im (actualPairElectricWritten F₁ y J) (actualPairMagneticWritten G F₁ y J 1)-
        (N/2) • cross3 v (actualRecoveryNativeCurvatureInTrueFrame (C y) J) at du
    rw [p₁,p₂] at du
    rw [sp,sa,sj,sn,sB,sC,sE₁,sB₁]
    exact du
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_true_positive_horizontal_section_and_its_own_original_contact_bound_yield_one_identical_paired_Dirac_Gauss_slot_with_all_four_EM_vectors_and_both_intrinsic_potential_and_lapse_first_rows_in_the_same_spatial_frame_before_any_zero_or_spin_conclusion
