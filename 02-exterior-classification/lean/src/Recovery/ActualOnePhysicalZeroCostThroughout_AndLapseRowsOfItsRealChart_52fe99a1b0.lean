import integration_tod3.RecoveryActualOnlyOnePhysicalNormalFrameIsNeededAtEachNodeForTheEntireOriginalStaticClassification
import integration_tod3.RecoveryActualClosureOfTheSameRegisteredComplexSecondMaxwellFieldGivesTheWrittenHarmonicEquationForLogLapse

namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRotation StationaryRicci ChartCovariance StationaryTransform StationaryPrimitive PairedGeometry SwitchedFlux EMClassification.PairedFlux KNConverse
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5400000

theorem actual_recovery_the_complex_second_field_on_the_prescribed_original_primitive_is_differentiable_and_closed_as_a_single_twoform
    (Ω:Set SpaceTimeModel) (g:Cov2) (Er Φ:SpaceTimeModel→ℂ) (F B:SpaceTimeModel→Two)
    (P:ActualOriginalRotationChart Ω g Er Φ F B) (w:SpaceTimeModel→V4)
    (ws:∀i,ContDiffOn ℝ ∞ (fun x=>w x i) Ω)
    (wt:∀x∈Ω,w x 0=1-registeredAngleD (originalU Er) (Real.pi/2) x)
    (wc:∀x∈Ω,dOne (dChartOne (fun v=>realToComplexSlot (w v)) x)=registeredPrimitiveTheta (originalU Er) B 0 x)
    (y:SpaceTimeModel) (hy:y∈Ω) (nz:originalU Er y≠0) :
    let Q:=registeredAngleSecond (originalU Er) B (fun _=>w) (Real.pi/2)
    (∀i j,DifferentiableAt ℝ (fun x=>Q x i j) y) ∧ dTwo (dChartTwo Q y)=0 := by
  intro Q
  let t:=Real.pi/2
  let U:=originalU Er
  have cs:Real.cos t=0:=Real.cos_pi_div_two
  have reg:chiAngle (U y) t≠0:=(kn_sZero_actual_angle_uses_U _).symm ▸ nz
  obtain ⟨old⟩:=actual_create_canonical_primitive Ω g Er B P.ernst
  have nt (x:SpaceTimeModel) (hx:x∈Ω):w x 0=1-(registeredAngleDenPoly U).eval x (Real.cos t):=by
    rw [actual_registered_den_poly_eval];exact wt x hx
  have ct (x:SpaceTimeModel) (hx:x∈Ω):dOne (dChartOne (fun z=>realToComplexSlot (w z)) x)=registeredPrimitiveTheta U B (Real.cos t) x:=cs.symm ▸ wc x hx
  obtain ⟨C,matchW⟩:=actual_fit_prescribed_theta_primitive Ω U B P.ernst.isOpen P.ernst.convex old (Real.cos t) (by rw [cs];norm_num) w ws nt ct
  have eq:C.angle t=w:=matchW
  have same:registeredAngleSecond U B C.angle t=Q:=by unfold Q registeredAngleSecond;rw [eq]
  have c:=actual_canonical_Maxwell_read_at Ω g Er Φ F B P C t y hy reg
  exact same ▸ ⟨c.2.1,c.2.2.1⟩

theorem actual_recovery_one_measured_physical_frame_and_the_positive_scalar_branch_give_a_smooth_closed_true_static_window_before_any_spatial_harmonic_equation
    (Ω:Set SpaceTimeModel) (g:Cov2) (Er Φ:SpaceTimeModel→ℂ) (F B:SpaceTimeModel→Two)
    (P:ActualOriginalRotationChart Ω g Er Φ F B) (safe:∀x∈Ω,0<1+g x 0 0) (sg:ℝ) (sign:sg=1 ∨ sg= -1) :
    let U:=originalU Er
    let t:=Real.pi/2
    let w:=actualRecoveryNativeGaugeFromOldMetric g (registeredAngleD U t)
    let W:=fun _:ℝ=>w
    let G:=registeredAngleMetric g U W t
    let F₁:=readRealTwo (registeredAngleFirst U Φ F B W t)
    let F₂:=registeredAngleSecond U B W t
    let Ω₀:=actualRecoveryPrescribedNativeSpatialCurvature w U B
    let N:=restMassTrueGraphLapse G
    let h:=restMassPhysicalSpatialBlock G
    let p:=fun x=>actualRecoveryOriginalNativePotentialP (U x)
    let b:=fun x=>actualRecoveryOriginalNativePotentialB (U x)
    (∀x∈Ω,∀v:Ix3→ℝ,v≠0→0<spinPhysicalQuadratic (h x) v) →
    (∀x∈Ω,0<p x ∧ (p x)^2=(N x)^2 ∧ spinPhysicalQuadratic (h x) (actualRecoveryTrueProductShift G x).ofLp+(b x)^2=0) →
    (∀x∈Ω,ActualRecoveryOneMeasuredOriginalNativePositiveStaticBook G F₁ (readRealTwo F₂) Ω₀ sg x) →
    ∀x∈Ω,(∀i j,DifferentiableAt ℝ (fun y=>F₂ y i j) x) ∧ dTwo (dChartTwo F₂ x)=0 ∧ IsWrittenSelfDual G F₂ x ∧
      actualRecoveryForwardStaticSlots (N x) (h x) (eAxis 0) (axisRead 0).toLinearMap (fderiv ℝ N x).toLinearMap
        restActualGraphProjection.toLinearMap (actualRecoveryRealTwoLegs (chartB G x)) (actualRecoveryRealTwoLegs (chartB (readRealTwo F₂) x)) := by
  intro U t w W G F₁ F₂ Ω₀ N h p b pos stat one
  obtain ⟨gs,lor,conn⟩:=actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart Ω g Er Φ F B P safe
  have book (x:SpaceTimeModel) (hx:x∈Ω):actualRecoveryNativeMeasuredPositiveStaticBook G F₁ (readRealTwo F₂) Ω₀ sg x:=by
    apply actual_recovery_a_single_original_normal_frame_and_its_zero_spin_cost_supplies_the_genuine_book_in_all_frames _ _ _ _ sg x _ _ (one x hx)
    · intro i j
      exact congrArg Complex.re ((actual_registered_angle_alternating U Φ F B W t x (P.Fskew x hx) (P.ernst.Hskew x hx)).1 i j)
    · exact actual_recovery_the_native_prescribed_spatial_curvature_is_skew Ω g Er Φ F B P w x hx
  obtain ⟨ws,wt,wc⟩:=actual_recovery_the_true_native_positive_spin_cost_forces_the_entire_original_primitive Ω g Er Φ F B P safe sg sign conn pos book
  have td (x:SpaceTimeModel) (hx:x∈Ω):0<(h x).det:=(rest_mass_actual_spacelike_written_block_has_adapted_frame G x (conn x hx) (lor x hx) (actual_registered_metric_symmetry g U W P.gSymm t x) (pos x hx)).1
  have ns:=((rest_mass_true_graph_lapse_and_normal_smooth G Ω gs lor td).1)
  have np (x:SpaceTimeModel) (hx:x∈Ω):0<N x:=(rest_mass_true_graph_normal_really_future_and_unit G x (conn x hx) (lor x hx) (td x hx)).1
  have nz (x:SpaceTimeModel) (hx:x∈Ω):U x≠0:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F B P x hx (safe x hx)
  have van (x:SpaceTimeModel) (hx:x∈Ω):actualRecoveryTrueProductShift G x=0 ∧ b x=0:=
    actual_recovery_the_zero_static_scalar_constant_uses_the_actual_positive_spatial_metric _ _ _ (pos x hx) (stat x hx).2.2
  have ur (x:SpaceTimeModel) (hx:x∈Ω):U x=(((1+N x)⁻¹:ℝ):ℂ):=by
    have a:=actual_recovery_positive_static_real_phase_and_transformation_scale_are_forced (p:=p x) (β:=1) (d₀:=0) (b:=b x) (np x hx) (stat x hx).1 (by norm_num) rfl
      (by rw [(stat x hx).2.1];ring) (by norm_num) (by rw [(van x hx).2];norm_num)
      (U x) (actual_recovery_the_second_Ernst_potential_generates_its_own_native_p_b_phase (U x) (nz x hx))
    exact a.2.2.2.1
  intro x hx
  have germ:∀ᶠ z in 𝓝 x,U z=(((1+N z)⁻¹:ℝ):ℂ):=(P.ernst.isOpen.eventually_mem hx).mono (fun z hz=>ur z hz)
  have grad:=actual_recovery_second_Maxwell_potential_itself_supplies_all_static_electric_gradient_rows Ω g Er Φ F B P w ws (fun a _=>wt a) wc x hx (np x hx)
    (((ns x hx).contDiffAt (P.ernst.isOpen.mem_nhds hx)).differentiableAt (by simp)) germ (conn x hx) (pos x hx) (van x hx).1
  obtain ⟨occ,J,jg,jo,jn,out⟩:=actual_recovery_registered_equality_cost_yields_same_trueproduct_and_inverse Ω g Er Φ F B P w ws (fun a _=>wt a) wc x hx (nz x hx) sg sign (conn x hx) (pos x hx)
  obtain ⟨K,price,curv⟩:=book x hx J jg jo jn
  obtain ⟨slot,cost,e₁,b₁,b₂⟩:=actual_recovery_zero_measured_static_cost_erases_all_three_true_normal_Maxwell_slots G F₁ (readRealTwo F₂) x J sg (N x) (np x hx)
    K (actualRecoveryNativeCurvatureInTrueFrame (Ω₀ x) J) curv price
  obtain ⟨_,pure,_,_,_⟩:=out slot cost e₁ b₁ b₂
  have raw (v z:SpaceTimeModel):chartB G x v z= -(N x)^2*v 0*z 0+endMatrixPair (h x) (restActualGraphProjection v) (restActualGraphProjection z):=by
    have f:=occ v z
    rw [(van x hx).1,smul_zero,smul_zero,add_zero,add_zero] at f;exact f
  obtain ⟨diff,closed⟩:=actual_recovery_the_complex_second_field_on_the_prescribed_original_primitive_is_differentiable_and_closed_as_a_single_twoform Ω g Er Φ F B P w ws (fun a _=>wt a) wc x hx (nz x hx)
  have dual:=(actual_recovery_prescribed_zero_angle_rotation_has_both_complex_duals Ω g Er Φ F B P w ws (fun a _=>wt a) wc x hx (nz x hx)).2.2.1
  exact ⟨diff,closed,dual,actual_recovery_same_zero_shift_metric_and_normal_electric_field_give_the_forward_horizontal_slots G (readRealTwo F₂) x (N x) (h x) (fderiv ℝ N x) _ raw pure grad⟩

#print axioms actual_recovery_the_complex_second_field_on_the_prescribed_original_primitive_is_differentiable_and_closed_as_a_single_twoform
#print axioms actual_recovery_one_measured_physical_frame_and_the_positive_scalar_branch_give_a_smooth_closed_true_static_window_before_any_spatial_harmonic_equation
end
end EMClassification.Tod3.Recovery
