import TOD2_FORWARD_KN_ACTUAL_AT_EVERY_POINT_OF_A_GENUINE_STATIONARY_SHEARED_ROOM_THE_PHYSICAL_HORIZONTAL_BASIS_HAS_ITS_OWN_VERTICAL_CURVATURE_BRACKET_WITHOUT_POINT_MATCHING_THE_GAUGES_AT_THAT_POINT_M96
import TOD2_FORWARD_KN_ACTUAL_A_POINT_MATCHED_TRUE_ELECTROVAC_GAUGE_ON_A_REGULAR_ORIGINAL_ROOM_HAS_ITS_OWN_FULL_NATIVE_SMOOTH_LORENTZ_METRIC_AND_GENU_H005BD588E4_M94
import integration_tod3.RecoveryActualZeroHorizontalCurvatureDeterminesTheFullNativeCanonicalPrimitiveCurlFromTheOriginalErnstFields
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic StationaryRicci StationaryTransform StationaryRotation ChartCovariance KNConverse
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
local notation "E" => SpaceTimeModel

theorem kn_actual_one_and_the_same_local_electrovac_primitive_centered_at_a_spacetime_event_supplies_the_smooth_native_moving_horizontal_frame_the_full_metric_and_its_vertical_commutator_on_the_entire_original_Ernst_room
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F K:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F K)
    (safe:∀z∈Ω,0<1+g z 0 0) (x:E) (hx:x∈Ω):
    let U:=originalU Er
    let t:=Real.pi/2
    let D:=registeredAngleD U t
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let G:=registeredAngleMetric g U (fun _=>w) t
    let Q:=fun z i j=>realExteriorChart w z i j-(registeredPrimitiveTheta U K 0 z i j).re
    ∃V:CanonicalRotationPrimitive Ω U K,
      let r:=V.angle t
      let b:=fun z=>w z-r z
      let e:=knActualShiftedHorizontalBasis b
      let A:=registeredAngleMetric g U V.angle t
      r x=w x ∧ (∀i,ContDiffOn ℝ ∞ (e i) Ω) ∧
      ∀z∈Ω,e 0 z=eAxis 0 ∧ (∀i j,chartB A z (e i z) (e j z)=G z i j) ∧
        (∀i j,chartTrueFieldBracket (e i) (e j) z=Q z i j • eAxis 0) ∧ (∀i,Q z 0 i=0) ∧ MetricConnectionAt A z:=by
  intro U t D w G Q
  have un(z:E) (hz:z∈Ω):U z≠0:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F K P z hz (safe z hz)
  obtain ⟨V,mt,_,time,_,curl⟩:=kn_actual_every_point_matched_canonical_horizontal_gauge_is_the_full_metric_read_of_a_genuine_electrovac_local_solution_on_its_own_smooth_moving_vertical_frame_in_a_true_open_germ Ω g Er K P.ernst x hx (un x hx)
  let r:=V.angle t
  let b:=fun z=>w z-r z
  let e:=knActualShiftedHorizontalBasis b
  let A:=registeredAngleMetric g U V.angle t
  have ws:∀i,ContDiffOn ℝ ∞ (fun z=>w z i) Ω:=(actual_recovery_original_Ernst_time_rows_and_the_three_spatial_curls_determine_the_entire_prescribed_primitive Ω g Er Φ F K P (fun z hz=>(safe z hz).ne')).1
  have rs(i:Ix4):ContDiffOn ℝ ∞ (fun z=>r z i) Ω:=by
    change ContDiffOn ℝ ∞ (fun z=>realThetaBlendZero (Real.cos t)*V.zero z i+realThetaBlendHalf (Real.cos t)*V.half z i) Ω
    exact (contDiffOn_const.mul (V.zeroSmooth i)).add (contDiffOn_const.mul (V.halfSmooth i))
  have bs(i:Ix4):ContDiffOn ℝ ∞ (fun z=>b z i) Ω:=(ws i).sub (rs i)
  have reg(i:Ix4):ContDiffOn ℝ ∞ (e i) Ω:=contDiffOn_const.add ((bs i).smul contDiffOn_const)
  refine ⟨V,mt,reg,?_⟩
  intro z hz
  have oo:=P.ernst.isOpen
  have nr(z:E) (hz:z∈Ω):r z 0=1-D z:=(actual_canonical_primitive_reads Ω U K oo V z hz).1 t
  have den:D z≠0:=by change Complex.normSq (chiAngle (U z) t)≠0;rw [kn_sZero_actual_angle_uses_U];exact (Complex.normSq_pos.mpr (un z hz)).ne'
  have st:(∑i,stationTime i*r z i)=1-D z:=by simpa [stationTime,ite_mul] using nr z hz
  have tr:=actual_added_primitive_metric_is_gauge (g z) stationTime (r z) (b z) (D z) den st
  have add:r z+b z=w z:=by change r z+(w z-r z)=w z;abel
  rw [add] at tr
  have wd(i:Ix4):DifferentiableAt ℝ (fun p=>w p i) z:=((ws i z hz).contDiffAt (oo.mem_nhds hz)).differentiableAt (by simp)
  have rd(i:Ix4):DifferentiableAt ℝ (fun p=>r p i) z:=((rs i z hz).contDiffAt (oo.mem_nhds hz)).differentiableAt (by simp)
  have db(i:Ix4) (u:E) (hu:u∈Ω):DifferentiableAt ℝ (fun p=>b p i) u:=((bs i u hu).contDiffAt (oo.mem_nhds hu)).differentiableAt (by simp)
  have old(i j:Ix4):realExteriorChart r z i j=(registeredPrimitiveTheta U K 0 z i j).re:=by
    have h:=congrArg (fun B:Two=>(B i j).re) (curl z hz)
    change (dOne (dChartOne (fun p=>realToComplexSlot (r p)) z) i j).re=_ at h
    rwa [actual_realEmb_exterior r z rd] at h
  have ds(i j:Ix4):chartPartial (fun v=>b v i) z j=chartPartial (fun v=>w v i) z j-chartPartial (fun v=>r v i) z j:=by
    have d:=(wd i).hasFDerivAt.sub (rd i).hasFDerivAt
    change fderiv ℝ ((fun v:E=>w v i)-(fun v:E=>r v i)) z (eAxis j)=_
    rw [d.fderiv];rfl
  have qq(i j:Ix4):realExteriorChart b z i j=Q z i j:=by
    change realExteriorChart b z i j=realExteriorChart w z i j-_
    rw [←old];unfold realExteriorChart;rw [ds,ds];ring
  have dt(i:Ix4):chartPartial (fun v=>b v i) z 0=0:=by
    have sv:translationInvariantOn (eAxis 0) (fun v=>b v i) Ω:=by
      intro a v hv va
      have rr:r (v+a • eAxis 0) i=r v i:=V.stationary (Real.cos t) i a v hv va
      have u:U (v+a • eAxis 0)=U v:=by change (1-Er _)/2=(1-Er v)/2;rw [P.ernst.ernstStationary a v hv va]
      have d:D (v+a • eAxis 0)=D v:=congrArg (fun u=>Complex.normSq (chiAngle u t)) u
      have ww(k:Ix4):w (v+a • eAxis 0) k=w v k:=by
        refine Fin.cases ?_ (fun j=>?_) k
        · exact congrArg (fun t:ℝ=>1-t) d
        · exact congrArg₂ (fun m q:ℝ=>m*q) (congrArg₂ (fun u v:ℝ=> -(u/(1+v))) d (P.gStationary 0 0 a v hv va)) (P.gStationary 0 j.succ a v hv va)
      exact congrArg₂ (fun a b:ℝ=>a-b) (ww i) rr
    exact actual_translationInvariant_direction_zero _ _ Ω oo sv (fun u hu=>(db i u hu).differentiableWithinAt) z hz
  have br:=(kn_actual_the_commutator_of_any_stationary_vertical_shear_basis_is_its_own_real_exterior_times_the_true_time_axis_at_every_event_without_pointwise_gauge_matching b z (fun i=>db i z hz) dt).2
  have b0:(fun v=>b v 0)=ᶠ[𝓝 z](fun _=>0):=by
    filter_upwards [oo.mem_nhds hz] with v hv
    exact sub_eq_zero.mpr (nr v hv).symm
  refine ⟨time z hz,fun i j=>?_,fun i j=>(br i j).trans (congrArg (fun a:ℝ=>a • eAxis 0) (qq i j)),?_,?_⟩
  · exact (kn_actual_one_pointwise_vertical_shear_frame_reads_the_whole_affine_tensor_congruence_in_its_four_actual_basis_vectors_for_an_arbitrary_bilinear_two_tensor A b z i j).trans (congrArg (fun R:FourMatrix=>R i j) tr.symm)
  · intro i
    rw [←qq]
    change chartPartial (fun v=>b v i) z 0-fderiv ℝ (fun v=>b v 0) z (eAxis i)=0
    rw [dt,b0.fderiv_eq];simp
  · exact (kn_actual_the_local_electrovac_representative_of_any_true_primitive_on_the_same_regular_original_Ernst_room_already_has_its_smooth_Lorentz_metric_and_actual_Levi_Civita_connection_at_every_native_point Ω g Er Φ F K P safe V).2.2.2 z hz

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_and_the_same_local_electrovac_primitive_centered_at_a_spacetime_event_supplies_the_smooth_native_moving_horizontal_frame_the_full_metric_and_its_vertical_commutator_on_the_entire_original_Ernst_room
