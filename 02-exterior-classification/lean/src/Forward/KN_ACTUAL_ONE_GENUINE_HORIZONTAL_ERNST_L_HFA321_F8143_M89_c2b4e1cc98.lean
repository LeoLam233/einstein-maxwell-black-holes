import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_ZERO_SPIN_GAUSS_FRAME_ON_THE_HORIZONTAL_CUT_ITSELF_PAYS_POSITIVITY_OF_EVERY_SPATIAL_DIRECTION_WITHOUT_ANOTHER_SECTION_METRIC_OR_A_SEPARATE_POSITIVITY_INPUT_M88
import TOD2_FORWARD_KN_ACTUAL_ONLY_THE_ORIGINAL_ZERO_SECTION_SPIN_BUDGET_IS_NEEDED_TO_PRODUCE_EVERY_TRANSFORMED_MAXWELL_GAUSS_READING_IN_THE_NATIVE_FOUR_DIMENSIONAL_STATIONARY_ROOM_M83
import TOD2_FORWARD_KN_ACTUAL_THE_ONE_MEASURED_ROTATING_GAUSS_FRAME_ALONE_IDENTIFIES_THE_TRUE_ELECTRIC_AND_LAPSE_GRADIENTS_WITH_THE_LOCAL_LOGARITHM_BEFORE_ANY_END_OR_GLOBAL_MASS_GAP_M49
import integration_tod3.RecoveryActualFlatKillingAffine
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5700000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_local_equality_on_the_horizontal_section_annihilates_the_full_true_mass_gap_differential_before_fixing_its_sign_or_invoking_a_real_inner_end
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (safe:∀z∈Ω,0<1+g z 0 0) (s:ℝ) (sgn:s=1∨s= -1):
    let U:=originalU Er
    let δ:=registeredAngleD U (Real.pi/2)
    let w:=actualRecoveryNativeGaugeFromOldMetric g δ
    let W:=fun _:ℝ=>w
    let G:=registeredAngleMetric g U W (Real.pi/2)
    let A:=registeredAngleFirst U Φ F H W (Real.pi/2)
    let B:=registeredAngleSecond U H W (Real.pi/2)
    let Ω₀:=actualRecoveryPrescribedNativeSpatialCurvature w U H
    let V₁:=fun z=>Φ z/U z
    let V₂:=knActualOriginalReducedSecondPotential Er
    let p:=fun z:E=> -(V₂ z).re
    let N:=restMassTrueGraphLapse G
    let S:=restTimeWrittenSlice 0
    (∀q:SpaceModel,S q∈Ω→knActualFullyMeasuredPhysicalGaussAt G (readRealTwo A) (readRealTwo B) Ω₀ s V₁ V₂ (S q)) →
    ∀q,S q∈Ω→ DifferentiableAt ℝ (p∘S) q ∧ DifferentiableAt ℝ (N∘S) q ∧ 0<N (S q) ∧
      HasFDerivAt (fun x=>(p (S x))^2-(N (S x))^2) (0:SpaceModel→L[ℝ]ℝ) q:=by
  intro U δ w W G A B Ω₀ V₁ V₂ p N S cut
  have cost:=kn_actual_the_genuine_original_four_dimensional_rotation_chart_and_its_one_spatial_zero_spin_measurement_give_the_full_registered_Gauss_book_everywhere_in_that_same_chart Ω g Er Φ F H P safe s cut
  have partialFrames (z:E) (hz:z∈Ω):knActualCanonicalRoundMeasuredGaussAt G (readRealTwo A) (readRealTwo B) Ω₀ s (V₂ z).im z:=
    (kn_actual_the_original_zero_Gauss_frame_forces_its_native_shape_to_vanish_and_pays_all_the_canonical_source_fields G (readRealTwo A) (readRealTwo B) Ω₀ s V₁ V₂ z (cost z hz)).1
  obtain ⟨ws,wt,wc,_⟩:=kn_actual_one_native_rotating_Gauss_frame_per_point_produces_its_own_primitive_and_all_signed_round_Maxwell_rows Ω g Er Φ F H P (fun z=>(V₂ z).im) safe s sgn partialFrames
  obtain ⟨gs,lor,conn⟩:=actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart Ω g Er Φ F H P safe
  intro q hq
  let y:=S q
  have pos:=kn_actual_the_source_zero_spin_measurement_itself_supplies_strict_three_metric_positivity_on_this_exact_original_horizontal_section G (readRealTwo A) (readRealTwo B) Ω₀ s V₁ V₂ y (cut q hq)
  have sy:(G y).transpose=G y:=actual_registered_metric_symmetry g U W P.gSymm (Real.pi/2) y
  have hd:0<(restMassPhysicalSpatialBlock G y).det:=(rest_mass_actual_spacelike_written_block_has_adapted_frame G y (conn y hq) (lor y hq) sy pos).1
  obtain ⟨_,nn,_,np,_⟩:=kn_actual_a_single_original_positive_spatial_minor_gives_a_true_ambient_regular_lapse_and_fully_lowered_unit_normal_germ G Ω P.ernst.isOpen gs lor conn y hq hd
  have nd:DifferentiableAt ℝ N y:=nn.differentiableAt (by simp)
  have un:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F H P y hq (safe y hq)
  obtain ⟨pp,_,_⟩:=kn_actual_the_negative_real_and_signed_imaginary_gradients_of_the_reduced_source_potential_are_the_two_genuine_time_contractions Ω g Er Φ F H P w ws (fun z _=>wt z) wc y hq un
  have pd:DifferentiableAt ℝ p y:=pp
  have dc:=rest_time_written_slice_hasFDerivAt 0 q
  have pv:DifferentiableAt ℝ (p∘S) q:=pd.comp q dc.differentiableAt
  have nv:DifferentiableAt ℝ (N∘S) q:=nd.comp q dc.differentiableAt
  have balance:=kn_actual_on_any_regular_spacelike_original_rotating_section_the_real_single_spin_cost_forces_N_times_dN_to_equal_p_times_dp_before_fixing_its_constant_or_sign Ω g Er Φ F H P safe s sgn y hq cost pos
  let dp:=fderiv ℝ (p∘S) q
  let dn:=fderiv ℝ (N∘S) q
  have bp(i:Ix3):dp (endUnitAxis i)=chartPartial p y i.succ:=rest_actual_on_same_slice_spatial_derivative p 0 q pd i
  have bn(i:Ix3):dn (endUnitAxis i)=chartPartial N y i.succ:=rest_actual_on_same_slice_spatial_derivative N 0 q nd i
  have hpd:HasFDerivAt (p∘S) dp q:=pv.hasFDerivAt
  have hnd:HasFDerivAt (N∘S) dn q:=nv.hasFDerivAt
  let J:SpaceModel→L[ℝ]ℝ:=(p y • dp+p y • dp)-(N y • dn+N y • dn)
  have diff:HasFDerivAt (fun x=>(p (S x))^2-(N (S x))^2) J q:=by
    simp only [pow_two]
    change HasFDerivAt ((p∘S)*(p∘S)-(N∘S)*(N∘S)) (((p∘S) q • dp + (p∘S) q • dp)-((N∘S) q • dn+(N∘S) q • dn)) q
    exact (hpd.mul hpd).sub (hnd.mul hnd)
  have j0:J=0:=by
    apply actual_recovery_linear_map_zero_on_three_axes
    intro i
    change p y*dp (endUnitAxis i)+p y*dp (endUnitAxis i)-(N y*dn (endUnitAxis i)+N y*dn (endUnitAxis i))=0
    rw [bp,bn,balance i];ring
  exact ⟨pv,nv,np,j0 ▸ diff⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_local_equality_on_the_horizontal_section_annihilates_the_full_true_mass_gap_differential_before_fixing_its_sign_or_invoking_a_real_inner_end
