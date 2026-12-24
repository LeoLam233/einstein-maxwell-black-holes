import integration_tod3.RecoveryActualCanonicalNativeStaticGaugeReadsItsCovariantShiftDirectlyFromTheOldMetric
import integration_tod3.RecoveryActualThetaPrimitiveAfterSameCurvatureZero

/-! On the genuine old stationary chart the time rows of d w = Theta
are forced by Ernst's contraction with T, the measured old metric,
and w(T)=1-D. The spatial rows come from the actual horizontal
curvature d w_sp - Theta_sp. Consequently zero physical c, not a
postulated full spacetime primitive, gives all sixteen complex slots. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRotation StationaryRicci ChartCovariance StationaryTransform StationaryPrimitive PairedGeometry
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000

theorem actual_recovery_the_registered_zero_angle_metric_scale_is_the_original_real_primitive_scale
    (U:SpaceTimeModel→ℂ) : registeredAngleD U (Real.pi/2)=(fun y=>Complex.normSq (registeredPrimitiveChi U 0 y)) := by
  funext y
  change Complex.normSq (chiAngle (U y) (Real.pi/2))=_
  rw [KNConverse.kn_sZero_actual_angle_uses_U]
  simp [registeredPrimitiveChi,denominator]

theorem actual_recovery_original_Ernst_time_rows_and_the_three_spatial_curls_determine_the_entire_prescribed_primitive
    (Ω:Set SpaceTimeModel) (g:Cov2) (Er Φ:SpaceTimeModel→ℂ) (F B:SpaceTimeModel→Two)
    (P:ActualOriginalRotationChart Ω g Er Φ F B) (safe:∀x∈Ω,1+g x 0 0≠0) :
    let U:=originalU Er
    let D:=registeredAngleD U (Real.pi/2)
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    (∀i,ContDiffOn ℝ ∞ (fun x=>w x i) Ω) ∧ (∀x,w x 0=1-D x) ∧
      ((∀x∈Ω,∀i j:Ix3,realExteriorChart w x i.succ j.succ=(registeredPrimitiveTheta U B 0 x i.succ j.succ).re) →
        ∀x∈Ω,dOne (dChartOne (fun v=>realToComplexSlot (w v)) x)=registeredPrimitiveTheta U B 0 x) := by
  intro U D w
  have dd:D=(fun y=>Complex.normSq (registeredPrimitiveChi U 0 y)):=actual_recovery_the_registered_zero_angle_metric_scale_is_the_original_real_primitive_scale U
  have ds:ContDiffOn ℝ ∞ D Ω:=by
    rw [dd];intro y hy
    exact (actual_registered_theta_smooth U B 0 y ∞ (((actual_originalU_smooth_on Ω Er P.ernst.ernstSmooth) y hy).contDiffAt (P.ernst.isOpen.mem_nhds hy))
      (fun a b=>(P.ernst.Hsmooth a b y hy).contDiffAt (P.ernst.isOpen.mem_nhds hy)) 0 0).2.contDiffWithinAt
  have ws:=actual_recovery_the_prescribed_native_gauge_is_smooth_from_the_original_cartesian_slots g D Ω ds (P.gSmooth 0) safe
  have st (i:Ix4):translationInvariantOn (eAxis 0) (fun p=>w p i) Ω:=by
    intro a x hx hh
    have u:U (x+a • eAxis 0)=U x:=by change (1-Er _)/2=(1-Er x)/2;rw [P.ernst.ernstStationary a x hx hh]
    have d:D (x+a • eAxis 0)=D x:=congrArg (fun c=>Complex.normSq (chiAngle c (Real.pi/2))) u
    refine Fin.cases ?_ (fun j=>?_) i
    · exact congrArg (fun k:ℝ=>1-k) d
    · change -(D _/(1+g _ 0 0))*g _ 0 j.succ=_
      have g0:g (x+a • eAxis 0) 0 0=g x 0 0:=P.gStationary 0 0 a x hx hh
      have gj:g (x+a • eAxis 0) 0 j.succ=g x 0 j.succ:=P.gStationary 0 j.succ a x hx hh
      rw [d,g0,gj];rfl
  refine ⟨ws,fun x=>rfl,?_⟩
  intro spatial x hx
  have wd (i:Ix4):DifferentiableAt ℝ (fun v=>w v i) x:=((ws i x hx).contDiffAt (P.ernst.isOpen.mem_nhds hx)).differentiableAt (by simp)
  obtain ⟨J,ji,jg⟩:=P.ernst.frame x hx
  have TH:=actual_fixed_chart_theta_from_Ernst g Er B 0 x J ji jg
    (((P.ernst.ernstSmooth x hx).contDiffAt (P.ernst.isOpen.mem_nhds hx)).differentiableAt (by simp))
    (fun a b=>((P.ernst.Hsmooth a b x hx).contDiffAt (P.ernst.isOpen.mem_nhds hx)).differentiableAt (by simp))
    (P.ernst.Hskew x hx) (P.ernst.Hdual x hx) (P.ernst.Hclosed x hx) (P.ernst.Hcontract x hx)
  have dt (j:Ix4):chartPartial (fun v=>w v j) x 0=0:=actual_translationInvariant_direction_zero (eAxis 0) _ Ω P.ernst.isOpen (st j) ((ws j).differentiableOn (by simp)) x hx
  have dir (j:Ix4):chartPartial (fun v=>w v 0) x j= -chartPartial D x j:=by
    have jac:=(((ds x hx).contDiffAt (P.ernst.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.const_sub (1:ℝ)
    change fderiv ℝ (fun v=>1-D v) x (eAxis j)=_
    rw [jac.fderiv];rfl
  let θ:=registeredPrimitiveTheta U B 0 x
  have time (j:Ix4):realExteriorChart w x 0 j=(θ 0 j).re:=by
    have h:(θ 0 j).re=chartPartial (fun y=>Complex.normSq (registeredPrimitiveChi U 0 y)) x j:=TH.2.2.1 j
    rw [←dd] at h
    unfold realExteriorChart;rw [dt,dir,zero_sub,neg_neg,h]
  have tr (a b:Ix4):(θ a b).re= -(θ b a).re:=TH.1 a b
  have et (a b:Ix4):realExteriorChart w x a b= -realExteriorChart w x b a:=by unfold realExteriorChart;ring
  have im (a b:Ix4):(θ a b).im=0:=actual_theta_entries_are_real (registeredPrimitiveChi U 0) (fun y=>scaleForm (((0:ℂ)-1)/2) (B y)) x a b
  funext a b
  rw [actual_realEmb_exterior w x wd a b]
  apply Complex.ext
  · change realExteriorChart w x a b=(θ a b).re
    refine Fin.cases (time b) (fun i=>?_) a
    refine Fin.cases ?_ (fun j=>spatial x hx i j) b
    exact (et i.succ 0).trans ((congrArg Neg.neg (time i.succ)).trans (tr i.succ 0).symm)
  · exact (im a b).symm

theorem actual_recovery_all_original_spacetime_primitive_slots_from_zero_physical_horizontal_curvature
    (Ω:Set SpaceTimeModel) (g:Cov2) (Er Φ:SpaceTimeModel→ℂ) (F B:SpaceTimeModel→Two)
    (P:ActualOriginalRotationChart Ω g Er Φ F B) (safe:∀x∈Ω,1+g x 0 0≠0) :
    let U:=originalU Er
    let D:=registeredAngleD U (Real.pi/2)
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    ∀(ρ:SpaceTimeModel→ℝ) (A:SpaceTimeModel→M3),
      (∀x∈Ω,ρ x≠0) → (∀x∈Ω,∀i j,A x i j= -A x j i) →
      (∀x∈Ω,horizontalCurvatureDensityRead (ρ x) (A x)=0) →
      (∀x∈Ω,∀i j:Ix3,A x i j=realExteriorChart w x i.succ j.succ-(registeredPrimitiveTheta U B 0 x i.succ j.succ).re) →
      (∀i,ContDiffOn ℝ ∞ (fun x=>w x i) Ω) ∧ (∀x,w x 0=1-D x) ∧
        ∀x∈Ω,dOne (dChartOne (fun v=>realToComplexSlot (w v)) x)=registeredPrimitiveTheta U B 0 x := by
  intro U D w ρ A nρ skew c curvature
  obtain ⟨smooth,time,curl⟩:=actual_recovery_original_Ernst_time_rows_and_the_three_spatial_curls_determine_the_entire_prescribed_primitive Ω g Er Φ F B P safe
  refine ⟨smooth,time,curl ?_⟩
  intro x hx i j
  have zero:=actual_horizontal_true_curvature_matrix_zero_from_same_c (ρ x) (nρ x hx) (A x) (skew x hx) _ rfl (c x hx)
  have k:=curvature x hx i j
  rw [zero] at k
  exact sub_eq_zero.mp k.symm

#print axioms actual_recovery_original_Ernst_time_rows_and_the_three_spatial_curls_determine_the_entire_prescribed_primitive
#print axioms actual_recovery_all_original_spacetime_primitive_slots_from_zero_physical_horizontal_curvature
end
end EMClassification.Tod3.Recovery