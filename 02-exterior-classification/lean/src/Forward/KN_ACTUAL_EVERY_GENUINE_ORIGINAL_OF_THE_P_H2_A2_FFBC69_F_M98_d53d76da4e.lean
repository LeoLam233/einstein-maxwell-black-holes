import TOD2_FORWARD_KN_ACTUAL_THE_REAL_COMBINED_HORIZONTAL_MAGNETIC_FIELD_IS_THE_RANK_PULL_OF_THE_ORIGINAL_KILLING_EXTERIOR_PLUS_THE_ACTUAL_EIGENFORM_CURVATURE_WITH_NO_ASSUMED_TRANSFORMED_EQUATIONS_M95
import TOD2_FORWARD_KN_ACTUAL_THE_TWO_REAL_PROJECTIVE_TIME_ROWS_AND_TWO_ORIGINAL_SPATIAL_PRODUCT_GERMS_CANCEL_ALL_RANK_MIXING_LEAVING_EXACTLY_THE_PRE_HB7B674E19A_M95
import integration_tod3.RecoveryActualCanonicalNativeStaticGaugeReadsItsCovariantShiftDirectlyFromTheOldMetric
import integration_tod3.StationaryActualCanonicalLocalFamily
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 StationaryPrimitive StationaryRicci StationaryTransform StationaryRotation KNConverse ChartCovariance
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2950000

theorem kn_actual_one_genuine_Ernst_Maxwell_room_produces_the_horizontal_curvature_field_identity_for_its_own_two_complex_fields_and_native_prescribed_gauge_with_no_external_Killing_curl_or_mass_or_spin_registration
    (Ω:Set SpaceTimeModel) (g:Cov2) (Er Φ:SpaceTimeModel→ℂ) (F H:SpaceTimeModel→Two)
    (P:ActualOriginalRotationChart Ω g Er Φ F H) (x:SpaceTimeModel) (hx:x∈Ω)
    (un:originalU Er x≠0) (safe:1+g x 0 0≠0) (i j:Ix3):
    let U:=originalU Er
    let t:=Real.pi/2
    let D:=registeredAngleD U t
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let f:=fun z=> -g z 0 0
    let m:=(1-f x)/(2*D x)
    let Q:=writtenAngleQFirst (U x) (Φ x) t
    let S:=addForms (registeredAngleSecond U H (fun _=>w) t x) (scaleForm (star Q) (registeredAngleFirst U Φ F H (fun _=>w) t x))
    let Θ:=complexReMatrix (registeredPrimitiveTheta U H 0 x)
    (S i.succ j.succ).re= -m*(realExteriorChart w x i.succ j.succ-Θ i.succ j.succ):=by
  intro U t D w f m Q S Θ
  let k:=fun z=>(1-f z)/D z
  let Y:=writtenStationaryY g
  let θ:=fun z=>complexReMatrix (registeredPrimitiveTheta U H 0 z)
  have oo:=P.ernst.isOpen
  have env:∀ᶠ z in 𝓝 x,z∈Ω:=oo.mem_nhds hx
  have dg(a b:Ix4) (z:SpaceTimeModel) (hz:z∈Ω):DifferentiableAt ℝ (fun p=>g p a b) z:=((P.gSmooth a b z hz).contDiffAt (oo.mem_nhds hz)).differentiableAt (by simp)
  have df:DifferentiableAt ℝ f x:=(dg 0 0 x hx).neg
  have dU:DifferentiableAt ℝ U x:=(((actual_originalU_smooth_on Ω Er P.ernst.ernstSmooth) x hx).contDiffAt (oo.mem_nhds hx)).differentiableAt (by simp)
  have den:D=(fun z=>Complex.normSq (U z)):=by
    funext z;change Complex.normSq (chiAngle (U z) t)=_;rw [kn_sZero_actual_angle_uses_U]
  have dd:DifferentiableAt ℝ D x:=by
    rw [den]
    have r:DifferentiableAt ℝ (fun z=>(U z).re) x:=Complex.reCLM.differentiableAt.comp x dU
    have b:DifferentiableAt ℝ (fun z=>(U z).im) x:=Complex.imCLM.differentiableAt.comp x dU
    simp only [Complex.normSq_apply];exact (r.mul r).add (b.mul b)
  have dn:D x≠0:=by rw [den];exact (Complex.normSq_pos.mpr un).ne'
  have qn:1-f x≠0:=by simpa only [f,sub_neg_eq_add] using safe
  have dc:DifferentiableAt ℝ (fun _:SpaceTimeModel=>(1:ℝ)) x:=differentiableAt_const _
  have invD:DifferentiableAt ℝ (fun z=>(D z)⁻¹) x:=dd.inv dn
  have dk:DifferentiableAt ℝ k x:=by
    apply ((dc.sub df).mul invD).congr_of_eventuallyEq
    exact Eventually.of_forall (fun z=>show (1-f z)/D z=(1-f z)*(D z)⁻¹ from div_eq_mul_inv _ _)
  have dw(a:Ix3):DifferentiableAt ℝ (fun z=>w z a.succ) x:=by
    change DifferentiableAt ℝ (fun z=> -(D z/(1+g z 0 0))*g z 0 a.succ) x
    have ig:DifferentiableAt ℝ (fun z=>(1+g z 0 0)⁻¹) x:=(dc.add (dg 0 0 x hx)).inv safe
    apply ((dd.mul ig).neg.mul (dg 0 a.succ x hx)).congr_of_eventuallyEq
    exact Eventually.of_forall (fun z=>by change -(D z/(1+g z 0 0))*g z 0 a.succ= -(D z*(1+g z 0 0)⁻¹)*g z 0 a.succ;rw [div_eq_mul_inv])
  have nearD:=dd.continuousAt.eventually (isOpen_compl_singleton.mem_nhds dn)
  have nearq:=(dc.sub df).continuousAt.eventually (isOpen_compl_singleton.mem_nhds qn)
  have mass:(fun z=>k z*D z)=ᶠ[𝓝 x](fun z=>1-f z):=nearD.mono (fun z nz=>div_mul_cancel₀ _ nz)
  have sp(a:Ix3):(fun z=>k z*w z a.succ)=ᶠ[𝓝 x](fun z=> -Y z a.succ):=by
    filter_upwards [nearD,nearq] with z nz qgood
    change D z≠0 at nz
    change 1- -g z 0 0≠0 at qgood
    rw [sub_neg_eq_add] at qgood
    change ((1- -g z 0 0)/D z)*(-(D z/(1+g z 0 0))*g z 0 a.succ)= -g z 0 a.succ
    rw [sub_neg_eq_add];field_simp [nz,qgood]
  have dY(a:Ix4):realExteriorChart Y x 0 a=chartPartial f x a:=by
    let st(b:Ix4):chartOnePartial Y x 0 b=0:=actual_translationInvariant_direction_zero _ _ Ω oo (P.gStationary 0 b) (fun z hz=>(dg 0 b z hz).differentiableWithinAt) x hx
    exact actual_normalized_stationary_zeta_contract Y f x st (Eventually.of_forall (fun z=>by change g z 0 0= - -g z 0 0;ring)) a
  obtain ⟨J,hJ,hMet⟩:=P.ernst.frame x hx
  have th:=actual_fixed_chart_theta_from_Ernst g Er H 0 x J hJ hMet (((P.ernst.ernstSmooth x hx).contDiffAt (oo.mem_nhds hx)).differentiableAt (by simp))
    (fun a b=>((P.ernst.Hsmooth a b x hx).contDiffAt (oo.mem_nhds hx)).differentiableAt (by simp))
    (P.ernst.Hskew x hx) (P.ernst.Hdual x hx) (P.ernst.Hclosed x hx) (P.ernst.Hcontract x hx)
  have eqD:(fun z=>Complex.normSq (registeredPrimitiveChi U 0 z))=D:=by
    rw [den];funext z;simp [registeredPrimitiveChi,denominator]
  have dθ(a:Ix4):θ x 0 a=chartPartial D x a:=by rw [←eqD];exact th.2.2.1 a
  have sk(a b:Ix4):θ x a b= -θ x b a:=th.1 a b
  have src:=kn_actual_the_two_registered_fields_in_their_same_horizontal_real_combination_equal_a_single_rank_pull_of_the_old_Killing_differential_and_the_true_mass_scaled_gravitational_curvature_at_any_event g U Φ F H (fun _=>w) x un (P.fErnst x hx) (P.correctedKilling x hx)
  have val:=congrArg (fun A:FourMatrix=>A i.succ j.succ) src
  let A:=actualRankA stationTime (w x) (D x)
  change 2*(S i.succ j.succ).re=(A.transpose*(writtenZetaExterior Y x+((1-stationaryNorm (g x) stationTime)/D x) • θ x)*A) i.succ j.succ at val
  rw [actual_norm_stationTime_is_coordinate] at val
  have curl:=kn_actual_the_actual_rank_pulled_Killing_and_primitive_spatial_rows_equal_minus_the_same_positive_weight_times_the_true_prescribed_curvature_defect_from_only_the_two_physical_scalar_jet_identities Y w f D k θ x dn dk dd df dw mass sp dY dθ sk i j
  change (A.transpose*(writtenZetaExterior Y x+k x • θ x)*A) i.succ j.succ=_ at curl
  change 2*(S i.succ j.succ).re=(A.transpose*(writtenZetaExterior Y x+k x • θ x)*A) i.succ j.succ at val
  rw [curl] at val
  have price:2*m=k x:=by change 2*((1-f x)/(2*D x))=(1-f x)/D x;ring
  change (S i.succ j.succ).re= -m*(realExteriorChart w x i.succ j.succ-θ x i.succ j.succ)
  rw [←price] at val;linarith only [val]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_genuine_Ernst_Maxwell_room_produces_the_horizontal_curvature_field_identity_for_its_own_two_complex_fields_and_native_prescribed_gauge_with_no_external_Killing_curl_or_mass_or_spin_registration
