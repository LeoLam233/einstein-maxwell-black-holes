import TOD2_FORWARD_KN_ACTUAL_EVERY_POINT_OF_A_GENUINE_STATIONARY_HORIZONTAL_GAUGE_HAS_THE_ENTIRE_MOVING_VERTICAL_BRACKET_EQUAL_TO_THE_ORIGINAL_EXTER_H6477C4300F_M102
import TOD2_FORWARD_KN_ACTUAL_THE_CORRECTED_HORIZONTAL_SHAPE_IS_THE_ACTUAL_SYMMETRIC_SECOND_FORM_OF_A_GENUINE_POINT_MATCHED_ELECTROVAC_REPRESENTATIVE_H845831368D_M100
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic StationaryRicci StationaryTransform StationaryRotation ChartCovariance KNConverse
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
local notation "E" => SpaceTimeModel

theorem kn_actual_a_single_genuine_electrovac_primitive_owns_its_smooth_full_horizontal_stationary_frame_with_the_true_Gauss_metric_and_original_measured_vertical_bracket_on_the_entire_regular_source_not_just_at_the_normalization_event
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F K:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F K)
    (safe:∀z∈Ω,0<1+g z 0 0) (x:E) (hx:x∈Ω):
    let U:=originalU Er
    let t:=Real.pi/2
    let D:=registeredAngleD U t
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let G:=registeredAngleMetric g U (fun _=>w) t
    let Q:=fun z:E=>fun i j:Ix4=>realExteriorChart w z i j-(registeredPrimitiveTheta U K 0 z i j).re
    ∃V:CanonicalRotationPrimitive Ω U K,
      let r:=V.angle t
      let e:=knActualShiftedHorizontalBasis (fun z=>w z-r z)
      let A:=registeredAngleMetric g U V.angle t
      r x=w x ∧ ∀z∈Ω,e 0 z=eAxis 0 ∧ (∀i,ContDiffAt ℝ ∞ (e i) z) ∧
        (∀i j,chartB A z (e i z) (e j z)=G z i j) ∧
        (∀i,chartTrueFieldBracket (fun _=>eAxis 0) (e i) z=0) ∧
        (∀i j,chartTrueFieldBracket (e i) (e j) z=Q z i j • eAxis 0) ∧
        (∀i,Q z i 0=0) ∧ ∀i j,Q z i j= -Q z j i:=by
  intro U t D w G Q
  let oo:=P.ernst.isOpen
  obtain ⟨V,mt,_,e₀,_,curl⟩:=kn_actual_every_point_matched_canonical_horizontal_gauge_is_the_full_metric_read_of_a_genuine_electrovac_local_solution_on_its_own_smooth_moving_vertical_frame_in_a_true_open_germ Ω g Er K P.ernst x hx
    (actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F K P x hx (safe x hx))
  let r:=V.angle t
  let b:=fun z=>w z-r z
  have ws:∀i,ContDiffOn ℝ ∞ (fun z=>w z i) Ω:=
    (actual_recovery_original_Ernst_time_rows_and_the_three_spatial_curls_determine_the_entire_prescribed_primitive Ω g Er Φ F K P (fun z hz=>(safe z hz).ne')).1
  have bs(i:Ix4) (z:E) (hz:z∈Ω):ContDiffAt ℝ ∞ (fun y=>b y i) z:=by
    have reg:=actual_registered_primitive_joint_reg V.zero V.half (t,z) ∞ i
      ((V.zeroSmooth i).contDiffAt (oo.mem_nhds hz)) ((V.halfSmooth i).contDiffAt (oo.mem_nhds hz))
    have rs:ContDiffAt ℝ ∞ (fun y=>r y i) z:=reg.comp z (contDiff_const.prodMk contDiff_id).contDiffAt
    exact ((ws i).contDiffAt (oo.mem_nhds hz)).sub rs
  have db(i:Ix4) (z:E) (hz:z∈Ω):DifferentiableAt ℝ (fun y=>b y i) z:=(bs i z hz).differentiableAt (by simp)
  have dt(z:E) (hz:z∈Ω) (i:Ix4):chartPartial (fun z=>b z i) z 0=0:=by
    have st:translationInvariantOn (eAxis 0) (fun z=>b z i) Ω:=by
      intro a z hz ha
      have rr:r (z+a • eAxis 0) i=r z i:=V.stationary (Real.cos t) i a z hz ha
      have u:U (z+a • eAxis 0)=U z:=by change (1-Er _)/2=(1-Er z)/2;rw [P.ernst.ernstStationary a z hz ha]
      have d:D (z+a • eAxis 0)=D z:=congrArg (fun c=>Complex.normSq (chiAngle c t)) u
      have www(k:Ix4):w (z+a • eAxis 0) k=w z k:=by
        refine Fin.cases ?_ (fun j=>?_) k
        · exact congrArg (fun v:ℝ=>1-v) d
        · exact congrArg₂ (fun m r:ℝ=>m*r) (congrArg₂ (fun u v:ℝ=> -(u/(1+v))) d (P.gStationary 0 0 a z hz ha)) (P.gStationary 0 j.succ a z hz ha)
      exact congrArg₂ (fun u v:ℝ=>u-v) (www i) rr
    exact actual_translationInvariant_direction_zero _ _ Ω oo st (fun w hw=>(db i w hw).differentiableWithinAt) z hz
  refine ⟨V,mt,?_⟩
  intro z hz
  have dn:D z≠0:=by
    change Complex.normSq (chiAngle (U z) t)≠0
    rw [kn_sZero_actual_angle_uses_U]
    exact (Complex.normSq_pos.mpr (actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F K P z hz (safe z hz))).ne'
  have r0:r z 0=1-D z:=(actual_canonical_primitive_reads Ω U K oo V z hz).1 t
  have nr: (∑i,stationTime i*r z i)=1-D z:=by simpa [stationTime,ite_mul] using r0
  have tr:=actual_added_primitive_metric_is_gauge (g z) stationTime (r z) (b z) (D z) dn nr
  have wb:r z+b z=w z:=by change r z+(w z-r z)=w z;abel
  rw [wb] at tr
  have rr(i:Ix4):DifferentiableAt ℝ (fun y=>r y i) z:=(actual_canonical_primitive_reads Ω U K oo V z hz).2.2.1 t i
  have dw(i:Ix4):DifferentiableAt ℝ (fun y=>w y i) z:=((ws i).contDiffAt (oo.mem_nhds hz)).differentiableAt (by simp)
  have rho(i j:Ix4):realExteriorChart r z i j=(registeredPrimitiveTheta U K 0 z i j).re:=by
    have localRow:=congrArg (fun B:Two=>(B i j).re) (curl z hz)
    change (dOne (dChartOne (fun p=>realToComplexSlot (r p)) z) i j).re=_ at localRow
    rw [actual_realEmb_exterior r z rr i j] at localRow
    exact localRow
  have dif(i j:Ix4):chartPartial (fun y=>b y i) z j=chartPartial (fun y=>w y i) z j-chartPartial (fun y=>r y i) z j:=
    congrArg (fun L:E→L[ℝ]ℝ=>L (eAxis j)) ((dw i).hasFDerivAt.sub (rr i).hasFDerivAt).fderiv
  have qq(i j:Ix4):realExteriorChart b z i j=Q z i j:=by
    change realExteriorChart b z i j=realExteriorChart w z i j-_
    rw [←rho];unfold realExteriorChart;rw [dif,dif];ring
  have b0:(fun y=>b y 0)=ᶠ[𝓝 z](fun _=>0):=by
    filter_upwards [oo.mem_nhds hz] with y hy
    exact sub_eq_zero.mpr ((actual_canonical_primitive_reads Ω U K oo V y hy).1 t).symm
  have br:=kn_actual_the_original_time_independence_of_a_true_vertical_shear_eliminates_all_its_quadratic_bracket_terms_at_every_event_without_setting_its_values_to_zero b z (fun i=>db i z hz) (dt z hz)
  refine ⟨e₀ z hz,?_,?_,br.2.1,?_,?_,?_⟩
  · intro i
    change ContDiffAt ℝ ∞ (fun y=>eAxis i+(b y i) • eAxis 0) z
    exact contDiffAt_const.add ((bs i z hz).smul contDiffAt_const)
  · intro i j
    exact (kn_actual_one_pointwise_vertical_shear_frame_reads_the_whole_affine_tensor_congruence_in_its_four_actual_basis_vectors_for_an_arbitrary_bilinear_two_tensor (registeredAngleMetric g U V.angle t) b z i j).trans (congrArg (fun A:FourMatrix=>A i j) tr.symm)
  · intro i j;rw [←qq];exact br.2.2 i j
  · intro i
    rw [←qq]
    change fderiv ℝ (fun y=>b y 0) z (eAxis i)-chartPartial (fun y=>b y i) z 0=0
    rw [b0.fderiv_eq,dt z hz i];simp
  · intro i j;rw [←qq,←qq];unfold realExteriorChart;ring
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_single_genuine_electrovac_primitive_owns_its_smooth_full_horizontal_stationary_frame_with_the_true_Gauss_metric_and_original_measured_vertical_bracket_on_the_entire_regular_source_not_just_at_the_normalization_event
