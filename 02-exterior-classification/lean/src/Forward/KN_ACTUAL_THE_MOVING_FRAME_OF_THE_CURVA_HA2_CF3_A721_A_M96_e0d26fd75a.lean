import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_VERTICAL_SHEAR_OF_A_POINT_MATCHED_ELECTROVAC_REPRESENTATIVE_HAS_ITS_ACTUAL_LIE_BRACKET_EXACTLY_EQUAL_TO_THE_EX_H55AAD5EE39_M95
import integration_tod3.RecoveryActualZeroHorizontalCurvatureDeterminesTheFullNativeCanonicalPrimitiveCurlFromTheOriginalErnstFields
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic StationaryRicci StationaryTransform StationaryRotation ChartCovariance KNConverse
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

theorem kn_actual_every_original_room_supplies_a_single_genuine_electrovac_primitive_whose_point_matched_moving_frame_has_the_full_canonical_metric_germ_and_its_true_vertical_bracket_is_the_measured_spatial_curvature_with_all_time_rows_zero
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F K:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F K)
    (safe:∀z∈Ω,1+g z 0 0≠0) (x:E) (hx:x∈Ω) (un:originalU Er x≠0):
    let U:=originalU Er
    let t:=Real.pi/2
    let D:=registeredAngleD U t
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let G:=registeredAngleMetric g U (fun _=>w) t
    let Q:FourMatrix:=fun i j=>realExteriorChart w x i j-(registeredPrimitiveTheta U K 0 x i j).re
    ∃V:CanonicalRotationPrimitive Ω U K,
      let r:=V.angle t
      let b:=fun z=>w z-r z
      let f:=knActualShiftedHorizontalBasis b
      r x=w x ∧ (∀i,DifferentiableAt ℝ (f i) x) ∧ (∀i,f i x=eAxis i) ∧
      (∀i j,(fun z=>chartB (registeredAngleMetric g U V.angle t) z (f i z) (f j z))=ᶠ[𝓝 x](fun z=>G z i j)) ∧
      (∀i j,chartTrueFieldBracket (f i) (f j) x=Q i j • f 0 x) ∧ (∀i,Q i 0=0) ∧ (∀i j,Q i j= -Q j i):=by
  intro U t D w G Q
  obtain ⟨V,mt,_,_,met,curl⟩:=kn_actual_every_point_matched_canonical_horizontal_gauge_is_the_full_metric_read_of_a_genuine_electrovac_local_solution_on_its_own_smooth_moving_vertical_frame_in_a_true_open_germ Ω g Er K P.ernst x hx un
  let r:=V.angle t
  let b:=fun z=>w z-r z
  let f:=knActualShiftedHorizontalBasis b
  have oo:=P.ernst.isOpen
  have ws:∀i,ContDiffOn ℝ ∞ (fun z=>w z i) Ω:=(actual_recovery_original_Ernst_time_rows_and_the_three_spatial_curls_determine_the_entire_prescribed_primitive Ω g Er Φ F K P safe).1
  have wd(i:Ix4) (z:E) (hz:z∈Ω):DifferentiableAt ℝ (fun p=>w p i) z:=((ws i z hz).contDiffAt (oo.mem_nhds hz)).differentiableAt (by simp)
  have rd(i:Ix4) (z:E) (hz:z∈Ω):DifferentiableAt ℝ (fun p=>r p i) z:=(actual_canonical_primitive_reads Ω U K oo V z hz).2.2.1 t i
  have db(i:Ix4) (z:E) (hz:z∈Ω):DifferentiableAt ℝ (fun p=>b p i) z:=(wd i z hz).sub (rd i z hz)
  have zero:b x=0:=by change w x-r x=0;exact sub_eq_zero.mpr mt.symm
  obtain ⟨ds,bas,br⟩:=kn_actual_at_a_true_point_matched_event_the_four_vertical_shear_fields_differentiate_to_the_four_real_scalar_partials_and_their_actual_Lie_bracket_is_the_antisymmetric_covector_jet_in_the_original_time_direction b x zero (fun i=>db i x hx)
  have old(i j:Ix4):realExteriorChart r x i j=(registeredPrimitiveTheta U K 0 x i j).re:=by
    have z:=congrArg (fun B:Two=>(B i j).re) (curl x hx)
    change (dOne (dChartOne (fun p=>realToComplexSlot (r p)) x) i j).re=_ at z
    rw [actual_realEmb_exterior r x (fun k=>rd k x hx) i j] at z
    exact z
  have diff(i j:Ix4):chartPartial (fun z=>b z i) x j=chartPartial (fun z=>w z i) x j-chartPartial (fun z=>r z i) x j:=by
    have d:=(wd i x hx).hasFDerivAt.sub (rd i x hx).hasFDerivAt
    exact congrArg (fun L:E→L[ℝ]ℝ=>L (eAxis j)) d.fderiv
  have qq(i j:Ix4):realExteriorChart b x i j=Q i j:=by
    change realExteriorChart b x i j=realExteriorChart w x i j-_
    rw [←old];unfold realExteriorChart;rw [diff,diff];ring
  have b0:(fun z=>b z 0)=ᶠ[𝓝 x](fun _=>0):=by
    filter_upwards [oo.mem_nhds hx] with z hz
    change 1-D z-r z 0=0
    exact sub_eq_zero.mpr ((actual_canonical_primitive_reads Ω U K oo V z hz).1 t).symm
  have dt(i:Ix4):chartPartial (fun z=>b z i) x 0=0:=by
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
    exact actual_translationInvariant_direction_zero _ _ Ω oo st (fun z hz=>(db i z hz).differentiableWithinAt) x hx
  refine ⟨V,mt,ds,bas,met,fun i j=>(br i j).trans (congrArg (fun a:ℝ=>a • f 0 x) (qq i j)),?_,?_⟩
  · intro i
    rw [←qq];change fderiv ℝ (fun z=>b z 0) x (eAxis i)-chartPartial (fun z=>b z i) x 0=0
    rw [b0.fderiv_eq,dt];simp
  · intro i j;rw [←qq,←qq];unfold realExteriorChart;ring

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_every_original_room_supplies_a_single_genuine_electrovac_primitive_whose_point_matched_moving_frame_has_the_full_canonical_metric_germ_and_its_true_vertical_bracket_is_the_measured_spatial_curvature_with_all_time_rows_zero
