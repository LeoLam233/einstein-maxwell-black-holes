import TOD2_FORWARD_KN_ACTUAL_THE_PROJECTED_NORMAL_SHAPE_ON_A_NONLINEARLY_RECHARTED_TRUE_HORIZONTAL_SECTION_IS_A_SINGLE_GENUINE_BILINEAR_FORM_IN_THE__HBEFF30A81B_M108
import TOD2_FORWARD_KN_ACTUAL_EVERY_SPECIFIED_REGULAR_ELECTROVAC_PRIMITIVE_HAS_THE_SAME_ORIGINAL_PHYSICAL_STATIONARY_HORIZONTAL_FRAME_GRAM_CURL_AND_TRUE_TIME_ROW_THROUGHOUT_THE_FULL_ERNST_ROOM_M105
import TOD2_FORWARD_KN_ACTUAL_IN_ANY_ELECTROVAC_REPRESENTATIVE_MATCHED_TO_THE_SAME_TRUE_SECTION_AT_ONE_EVENT_ITS_FULL_CORRECTED_HORIZONTAL_SECOND_FOR_HCCFF5E64C4_M105
import TOD2_FORWARD_KN_ACTUAL_ONE_GENUINE_ERNST_SOURCE_AND_ITS_SPACELIKE_ORIGINAL_SECTION_AUTOMATICALLY_GENERATE_BOTH_THE_UNIT_NORMAL_AND_THE_CURL_IN_THE_SAME_ORIENTED_GAUSS_COORDINATES_M107
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry SwitchedFlux StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
local notation "E" => SpaceTimeModel

theorem kn_actual_for_every_true_point_matched_electrovac_primitive_and_positive_physical_horizontal_section_the_symmetrized_normal_shape_of_the_actual_recharted_Gauss_frame_is_exactly_the_same_original_spin_slot_KH_before_any_cost_can_vanish
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F K:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F K)
    (safe:∀z∈Ω,0<1+g z 0 0) (x:E) (hx:x∈Ω)
    (V:CanonicalRotationPrimitive Ω (originalU Er) K) (C:Ix3→Ix3→E→ℝ):
    let U:=originalU Er
    let t:=Real.pi/2
    let w:=actualRecoveryNativeGaugeFromOldMetric g (registeredAngleD U t)
    let G:=registeredAngleMetric g U (fun _=>w) t
    let Ω₀:=actualRecoveryPrescribedNativeSpatialCurvature w U K
    let A:=registeredAngleMetric g U V.angle t
    let b:=fun z=>w z-V.angle t z
    let e:=knActualShiftedHorizontalBasis b
    let n:=fun z=>knActualMovingHorizontalVector e z (restMassTrueGraphNormal G z)
    let M:=knActualNativeHorizontalSpinTetrad G x
    let J:=actualRecoveryNativeSpatialFrameBlock M
    let W:=knActualHorizontalBasisChange (fun i:Ix3=>e i.succ) C
    let Sh:=knActualNonlinearAmbientNormalShapeRow A W n
    let Kh:M3:=fun i j=>(Sh i j x+Sh j i x)/2
    V.angle t x=w x → (∀a i,DifferentiableAt ℝ (C a i) x) → (∀a i,C a i x=J a i) →
    (∀u:Tangent,u≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G x) u) →
      Kh=knActualOrthonormalCorrectedHorizontalShapeInTrueFrame G Ω₀ M x:=by
  intro U t w G Ω₀ A b e n M J W Sh Kh mt dc cols sp
  let ν:=restMassTrueGraphNormal G x
  have data:=actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart Ω g Er Φ F K P safe
  have gconn:=data.2.2 x hx
  have sy: (G x).transpose=G x:=actual_registered_metric_symmetry g U (fun _=>w) P.gSymm t x
  obtain ⟨_,plus,gram,ax,_,_⟩:=kn_actual_the_preferred_triangular_spin_frame_of_the_true_horizontal_metric_is_the_whole_spatial_part_of_an_explicit_original_oriented_normal_tetrad_without_any_further_normalization_or_pointwise_choice G x gconn (data.2.1 x hx) sy sp
  have ht:=kn_actual_every_true_electrovac_primitive_that_agrees_at_the_marked_event_of_the_same_genuine_horizontal_graph_produces_its_corrected_shape_in_every_actual_spin_tetrad_without_any_assumed_jet_registration Ω g Er Φ F K P safe V x hx sp mt M gram plus ax
  have sm:=(kn_actual_every_specified_original_electrovac_primitive_not_just_a_separately_chosen_one_has_the_full_stationary_physical_horizontal_frame_metric_and_curl_on_the_same_Ernst_room Ω g Er Φ F K P safe V x hx).2.1
  have ac:MetricConnectionAt A x:=(kn_actual_the_local_electrovac_representative_of_any_true_primitive_on_the_same_regular_original_Ernst_room_already_has_its_smooth_Lorentz_metric_and_actual_Levi_Civita_connection_at_every_native_point Ω g Er Φ F K P safe V).2.2.2 x hx
  have b0:b x=0:=sub_eq_zero.mpr mt.symm
  have atx(i:Ix4):e i x=eAxis i:=by
    change eAxis i+b x i • eAxis 0=eAxis i
    rw [b0];simp
  have nn:n x=ν:=by
    change (∑i:Ix4,restMassTrueGraphNormal G x i • e i x)=_
    simp only [atx,sum_smul_eAxis,ν]
  have met:A x=G x:=by unfold A G registeredAngleMetric transformedPhysicalMetric;rw [mt]
  have bmet(u v:E):chartB A x u v=chartB G x u v:=by
    simp only [chartB_eval,met]
  have sl:0<(restMassPhysicalSpatialBlock G x).det:=(rest_mass_actual_spacelike_written_block_has_adapted_frame G x gconn (data.2.1 x hx) sy sp).1
  obtain ⟨_,_,_,lc⟩:=rest_mass_true_graph_normal_really_future_and_unit G x gconn (data.2.1 x hx) sl
  have perp(a:Ix3):chartB A x (n x) (e a.succ x)=0:=by
    rw [bmet,nn,atx]
    have v:=rest_mass_foliation_normal_covector_reads_time G (restMassTrueGraphNormal G) (restMassTrueGraphLapse G) x (eAxis a.succ) lc
    have ez:(eAxis a.succ) 0=(0:ℝ):=by simp [eAxis,Ne.symm (Fin.succ_ne_zero a)]
    simpa only [ν,ez,mul_zero] using v
  have conv:=(kn_actual_the_normal_shape_of_a_smooth_moving_horizontal_frame_transforms_as_one_true_bilinear_tensor_on_the_same_original_slice_because_the_derivatives_of_the_rechart_are_orthogonal_to_the_same_normal A (fun i:Ix3=>e i.succ) C n x (fun i=>(sm i.succ).differentiableAt (by simp)) dc perp).2
  let H:=fun a b:Ix3=>chartB A x (normChartNabla A (e b.succ) x (e a.succ x)) ν
  have ss:(fun a b:Ix3=>(knActualNonlinearAmbientNormalShapeRow A (fun i:Ix3=>e i.succ) n a b x+
      knActualNonlinearAmbientNormalShapeRow A (fun i:Ix3=>e i.succ) n b a x)/2)=(fun a b=> -(H a b+H b a)/2):=by
    funext a b
    simp only [knActualNonlinearAmbientNormalShapeRow,nn,ac.symm ν,H]
    ring
  have jj:(fun a i=>C a i x)=J:=funext (fun a=>funext (cols a))
  rw [jj,ss] at conv
  exact conv.trans ht
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_for_every_true_point_matched_electrovac_primitive_and_positive_physical_horizontal_section_the_symmetrized_normal_shape_of_the_actual_recharted_Gauss_frame_is_exactly_the_same_original_spin_slot_KH_before_any_cost_can_vanish
