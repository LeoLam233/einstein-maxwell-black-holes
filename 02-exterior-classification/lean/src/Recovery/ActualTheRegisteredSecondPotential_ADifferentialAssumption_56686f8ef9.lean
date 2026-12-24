import integration_tod3.RecoveryActualVanishingTrueSpinCostInThePhysicalNativeRotatedChartForcesTheOriginalForwardSection

/-! The three previously used scalar first-law rows on the actual
positive static sheet follow from the original second Maxwell
potential itself. Its registered value is (U-1)/U=-N. Once the true
shift is zero the real normalized time vector is N n, so contraction
of that very two-form reads all spatial derivatives with the correct
sign. Nothing is inferred by differentiating a pointwise equality. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRotation StationaryRicci ChartCovariance StationaryTransform PairedGeometry KNConverse
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000

theorem actual_recovery_second_stationary_potential_on_the_real_positive_static_germ
    (a:ℝ) (ap:0<a) (U:ℂ) (eq:U=(((1+a)⁻¹:ℝ):ℂ)) : -(1-U)/U= -(a:ℂ) := by
  have non:(1+(a:ℂ))≠0:=by exact_mod_cast (show 1+a≠0 by linarith)
  rw [eq];push_cast;field_simp [non];ring

theorem actual_recovery_when_the_true_shift_is_zero_the_normal_times_lapse_is_the_original_time_axis
    (G:Cov2) (y:SpaceTimeModel) (conn:MetricConnectionAt G y) (lor:(G y).det<0) (sy:(G y).transpose=G y)
    (pos:∀a:Ix3→ℝ,a≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G y) a)
    (zero:actualRecoveryTrueProductShift G y=0) :
    (restMassTrueGraphLapse G y) • (restMassTrueGraphNormal G y).ofLp=frameUnit 0 := by
  let N:=restMassTrueGraphLapse G y
  let n:=restMassTrueGraphNormal G y
  obtain ⟨hd,_,_,_,_⟩:=rest_mass_actual_spacelike_written_block_has_adapted_frame G y conn lor sy pos
  obtain ⟨_,_,unit,lower⟩:=rest_mass_true_graph_normal_really_future_and_unit G y conn lor hd
  have n0:N*n 0=1:=by
    have d:=rest_mass_foliation_normal_covector_reads_time G _ _ y n lower
    rw [unit] at d
    change (-1:ℝ)= -N*n 0 at d
    linarith only [d]
  funext a
  refine Fin.cases ?_ (fun i=>?_) a
  · change N*n 0=(frameUnit 0) 0
    simpa [frameUnit] using n0
  · have k:=congrArg (fun X:SpaceModel=>X i) zero
    change (-N)*n i.succ=0 at k
    change N*n i.succ=(frameUnit 0) i.succ
    rw [show (frameUnit 0) i.succ=(0:ℝ) by simp [frameUnit]]
    linarith only [k]

theorem actual_recovery_second_Maxwell_potential_itself_supplies_all_static_electric_gradient_rows
    (Ω:Set SpaceTimeModel) (g:Cov2) (Er Φ:SpaceTimeModel→ℂ) (F H:SpaceTimeModel→Two)
    (P:ActualOriginalRotationChart Ω g Er Φ F H) (w:SpaceTimeModel→V4)
    (wS:∀i,ContDiffOn ℝ ∞ (fun a=>w a i) Ω)
    (wT:∀a∈Ω,w a 0=1-registeredAngleD (originalU Er) (Real.pi/2) a)
    (wC:∀a∈Ω,dOne (dChartOne (fun p=>realToComplexSlot (w p)) a)=registeredPrimitiveTheta (originalU Er) H 0 a)
    (y:SpaceTimeModel) (hy:y∈Ω) :
    let t:=Real.pi/2
    let U:=originalU Er
    let W:=fun _:ℝ=>w
    let G:=registeredAngleMetric g U W t
    let F₂:=registeredAngleSecond U H W t
    let N:=restMassTrueGraphLapse G
    let n:=restMassTrueGraphNormal G y
    let E₂:=fun v=> -frameTwoEval (readRealTwo F₂ y) n.ofLp v
    0<N y → DifferentiableAt ℝ N y →
    (∀ᶠ a in 𝓝 y,U a=(((1+N a)⁻¹:ℝ):ℂ)) →
    MetricConnectionAt G y → (∀v:Ix3→ℝ,v≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G y) v) →
    actualRecoveryTrueProductShift G y=0 →
    ∀i:Ix3,fderiv ℝ N y (eAxis i.succ)=N y*E₂ (frameUnit i.succ) := by
  intro t U W G F₂ N n E₂ positive diff real conn pos zero i
  have nz:U y≠0:=by
    rw [real.self_of_nhds];exact_mod_cast inv_ne_zero (show 1+N y≠0 by linarith)
  obtain ⟨phys,_,_⟩:=actual_recovery_prescribed_zero_angle_rotation_has_both_complex_duals Ω g Er Φ F H P w wS wT wC y hy nz
  have normal:N y • n.ofLp=frameUnit 0:=actual_recovery_when_the_true_shift_is_zero_the_normal_times_lapse_is_the_original_time_axis G y conn phys.1.1
    (actual_registered_metric_symmetry g U W P.gSymm t y) pos zero
  let pot:=fun a:SpaceTimeModel=>manuscriptV₂ Er (sinAngle t) a/chiAngle (U a) t
  have germ:pot=ᶠ[𝓝 y] (fun a=> -(N a:ℂ)):=by
    have near:∀ᶠ a in 𝓝 y,0<N a:=diff.continuousAt.eventually (isOpen_lt continuous_const continuous_id |>.eventually_mem positive)
    filter_upwards [real,near] with a ha hb
    change -(sinAngle (Real.pi/2))*(1-U a)/chiAngle (U a) (Real.pi/2)=_
    rw [kn_sZero_actual_angle_uses_U,show sinAngle (Real.pi/2)=1 by simp [sinAngle],neg_one_mul]
    exact actual_recovery_second_stationary_potential_on_the_real_positive_static_germ (N a) hb (U a) ha
  have slot:=congrFun phys.2.2 i.succ
  change iTwo (realToComplexSlot stationTime) (F₂ y) i.succ=fderiv ℝ pot y (eAxis i.succ) at slot
  have ti:iTwo (realToComplexSlot stationTime) (F₂ y) i.succ=F₂ y 0 i.succ:=by simp [iTwo,realToComplexSlot,stationTime,Fin.sum_univ_succ]
  have derivative:=((Complex.ofRealCLM.hasFDerivAt.comp y diff.hasFDerivAt).neg).fderiv
  rw [ti,germ.fderiv_eq] at slot
  have der:fderiv ℝ (fun a=> -(N a:ℂ)) y= -(Complex.ofRealCLM.comp (fderiv ℝ N y)):=derivative
  rw [der] at slot
  have er:readRealTwo F₂ y 0 i.succ= -(fderiv ℝ N y (eAxis i.succ)):=congrArg Complex.re slot
  have nm:=frameTwoEval_smul_left (readRealTwo F₂ y) (N y) n.ofLp (frameUnit i.succ)
  rw [normal,frameTwoEval_axes,er] at nm
  change fderiv ℝ N y (eAxis i.succ)=N y* -(frameTwoEval (readRealTwo F₂ y) n.ofLp (frameUnit i.succ))
  linarith only [nm]

#print axioms actual_recovery_when_the_true_shift_is_zero_the_normal_times_lapse_is_the_original_time_axis
#print axioms actual_recovery_second_Maxwell_potential_itself_supplies_all_static_electric_gradient_rows
end
end EMClassification.Tod3.Recovery