import TOD2_FORWARD_KN_ACTUAL_THE_TWO_REAL_SOURCE_GRADIENTS_OF_THE_SAME_REDUCED_SECOND_ER_NST_POTENTIAL_ARE_THE_TIME_ROWS_OF_THE_TRUE_FIELD_AND_ITS_ORIENTED_HODGE_M42
import TOD2_FORWARD_KN_ACTUAL_ORIGINAL_CLOSED_COMPLEX_SECOND_MAXWELL_AND_THE_TRUE_ROTATING_ADM_SLICE_FORCE_THE_CONE_LOG_POTENTIAL_HARMONIC_BEFORE_POLAR_DEVELOPMENT_M40
import TOD2_FORWARD_KN_ACTUAL_THE_COVARIANT_CARTAN_SCALAR_OF_THE_GENUINE_SPATIAL_SHIFT_HAS_ZERO_DIFFERENTIAL_FROM_THE_ORIGINAL_PAIRED_FRAME_ALONE_WITHOUT_KILLING_HARMONIC_OR_MAGNETIC_INPUT_M45
import TOD2_FORWARD_KN_ACTUAL_THE_PRESCRIBED_HORIZONTAL_SLICE_OWNS_AT_EVERY_EVENT_A_REAL_SMOOTH_LOCAL_TWO_FIELD_ELECTROVAC_GAUGE_WITH_THE_SAME_METRIC_AND_BOTH_FULL_FIELDS_AND_ALL_FOUR_POTENTIAL_ROWS_M92
import TOD2_FORWARD_KN_ACTUAL_EVERY_PRESCRIBED_CANONICAL_HORIZONTAL_EVENT_HAS_BOTH_EXACT_WRITTEN_HODGES_AND_ALTERNATING_FIELDS_FROM_ITS_POINT_MATCHED_ELECTROVAC_REPRESENTATIVE_WITHOUT_A_GLOBAL_PRIMITIVE_M92
import integration_tod3.RecoveryActualLocalHessianHarmonicTrace
import TOD2_FORWARD_KN_ACTUAL_TRUE_KILLING_COVECTOR_PAIRED_WITH_THE_SOLE_ORIGINAL_SECOND_MAXWELL_AND_ITS_ACTUAL_ERNST_POTENTIAL_M45
import TOD2_FORWARD_KN_ACTUAL_THE_HALF_EXTERIOR_OF_THE_ORIGINAL_SHIFT_IS_THE_ROTATION_OF_ITS_OWN_TRUE_SECOND_FIELD_IN_THE_ACTUAL_ORIENTED_SPATIAL_SPIN_FRAME_M52
/-! The vanishing first field is a global physical fact and the canonical
primitive is the original one.  These suffice to read the true second
field in the Ricci tensor and in the Killing two-form; no off-center
zero spin frame is hypothesized.  In the spacelike zero-clock section
the second read gives precisely the skew spatial rotation used in the
nonstatic Bochner branch.  This is valid with nonzero shift. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRicci StationaryTransform ChartCovariance PairedGeometry StationaryRotation StationaryPrimitive SwitchedFlux KNConverse EMClassification.PairedFlux
open scoped Topology Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
local notation "E" => SpaceTimeModel

theorem kn_actual_on_any_genuine_canonical_primitive_its_true_single_remaining_Maxwell_field_pays_the_full_Einstein_equations_and_the_exact_original_Killing_exterior_without_a_new_Gauss_room_or_a_new_tetrad
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (safe:∀z∈Ω,0<1+g z 0 0) (x:E) (hx:x∈Ω):
    let U:=originalU Er
    let D:=registeredAngleD U (Real.pi/2)
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let W:=fun _:ℝ=>w
    let G:=registeredAngleMetric g U W (Real.pi/2)
    let A:=registeredAngleFirst U Φ F H W (Real.pi/2)
    let B:=registeredAngleSecond U H W (Real.pi/2)
    (∀i,ContDiffOn ℝ ∞ (fun z=>w z i) Ω) →
    (∀z∈Ω,dOne (dChartOne (fun y=>realToComplexSlot (w y)) z)=registeredPrimitiveTheta U H 0 z) →
    A x=0 → EinsteinMaxwellAt G (readRealTwo B) x ∧
      ∀i k:Ix4,writtenKillingTwo G (fun _=>eAxis 0) x i k=2*((knActualOriginalReducedSecondPotential Er x).re*(B x i k).re+
        (knActualOriginalReducedSecondPotential Er x).im*(B x i k).im):=by
  intro U D w W G A B ws wc zero
  have wt(z:E):w z 0=1-D z:=rfl
  let t:=Real.pi/2
  have un:U x≠0:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F H P x hx (safe x hx)
  obtain ⟨phys,_,_,_,_⟩:=actual_recovery_prescribed_zero_angle_rotation_has_both_complex_duals Ω g Er Φ F H P w ws (fun z _=>wt z) wc x hx un
  have erase:readRealTwo A x=0:=by ext i j;exact congrArg (fun Z:Two=>(Z i j).re) zero
  constructor
  · refine ⟨?_,phys.1.2.2.2.2⟩
    intro i j
    have z:emStress G (readRealTwo A) x i j=0:=by simp [emStress,erase]
    have e:ricci G x i j=2*(emStress G (readRealTwo A) x i j+emStress G (readRealTwo B) x i j):=phys.1.2.1 i j
    rw [z,zero_add] at e
    exact e
  intro i k
  have chi:chiAngle (U x) t≠0:=(kn_sZero_actual_angle_uses_U _).symm ▸ un
  have ed:DifferentiableAt ℝ Er x:=(P.ernst.ernstSmooth.contDiffAt (P.ernst.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have ud:DifferentiableAt ℝ U x:=by change DifferentiableAt ℝ (fun z=>(1-Er z)/2) x;fun_prop
  have us:translationInvariantOn (eAxis 0) U Ω:=by
    intro r x hx hy
    change (1-Er (x+r • eAxis 0))/2=(1-Er x)/2
    rw [P.ernst.ernstStationary r x hx hy]
  have ds:translationInvariantOn (eAxis 0) D Ω:=by
    intro r x hx hy
    change Complex.normSq (chiAngle (U (x+r • eAxis 0)) t)=Complex.normSq (chiAngle (U x) t)
    rw [us r x hx hy]
  have sw (a:Ix4):translationInvariantOn (eAxis 0) (fun z=>w z a) Ω:=by
    intro r x hx hy
    have gg:g (x+r • eAxis 0)=g x:=Matrix.ext (fun i j=>P.gStationary i j r x hx hy)
    change actualRecoveryNativeGaugeFromOldMetric g D (x+r • eAxis 0) a=actualRecoveryNativeGaugeFromOldMetric g D x a
    unfold actualRecoveryNativeGaugeFromOldMetric
    rw [ds r x hx hy,gg]
  have kg (i j:Ix4):chartPartial (fun a=>g a i j) x 0=0:=
    actual_translationInvariant_direction_zero _ _ _ P.ernst.isOpen (P.gStationary i j) ((P.gSmooth i j).differentiableOn (by simp)) x hx
  have kw (i:Ix4):chartOnePartial w x 0 i=0:=actual_translationInvariant_direction_zero _ _ _ P.ernst.isOpen (sw i) ((ws i).differentiableOn (by simp)) x hx
  have curl:=actual_primitiveTheta_as_angle U H t x
  rw [show Real.cos t=0 from Real.cos_pi_div_two] at curl
  have kr:=actual_registered_movedKilling_read g U Φ F H W t x chi (Filter.Eventually.of_forall wt)
    (fun i j=>((P.gSmooth i j).contDiffAt (P.ernst.isOpen.mem_nhds hx)).differentiableAt (by simp)) ud
    (fun i=>((ws i).contDiffAt (P.ernst.isOpen.mem_nhds hx)).differentiableAt (by simp))
    kg kw ((wc x hx).trans curl) (P.correctedKilling x hx)
  have z:=actual_registered_shiftedKilling_is_true_written_exterior g U Φ F H W t x (P.fErnst x hx) chi kr i k
  have ph:writtenAngleQSecond (U x) t=knActualOriginalReducedSecondPotential Er x:=by
    change 1-(1+cosAngle t)/chiAngle (U x) t= -(sinAngle t)*(1-U x)/chiAngle (U x) t
    rw [show cosAngle t=0 by simp [t,cosAngle],show sinAngle t=1 by simp [t,sinAngle],kn_sZero_actual_angle_uses_U]
    field_simp [un]
    ring
  change Real.sin t*writtenKillingTwo G (fun _=>eAxis 0) x i k=
    2*((writtenAngleQFirst (U x) (Φ x) t).re*(A x i k).re+(writtenAngleQFirst (U x) (Φ x) t).im*(A x i k).im+
      (writtenAngleQSecond (U x) t).re*(B x i k).re+(writtenAngleQSecond (U x) t).im*(B x i k).im) at z
  simpa [zero,ph,t,Real.sin_pi_div_two] using z

theorem kn_actual_the_genuine_Killing_exterior_of_the_original_chart_reads_the_same_electric_rotation_twoform_of_the_original_shift_on_the_full_spacelike_slice_without_changing_the_Dirac_frame
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F K:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F K)
    (safe:∀z∈Ω,0<1+g z 0 0) (t d:ℝ) (x:SpaceModel):
    let U:=originalU Er
    let W:=fun _:ℝ=>actualRecoveryNativeGaugeFromOldMetric g (registeredAngleD U (Real.pi/2))
    let G:=registeredAngleMetric g U W (Real.pi/2)
    let A:=registeredAngleFirst U Φ F K W (Real.pi/2)
    let B:=registeredAngleSecond U K W (Real.pi/2)
    let v:=restTimeWrittenSlice t
    let V:=knActualOriginalReducedSecondPotential Er
    let p:=fun z:E=> -(V z).re
    let b:=fun z:SpaceModel=>(V (v z)).im
    let O:=v ⁻¹' Ω
    let h:=fun z=>restMassPhysicalSpatialBlock G (v z)
    let N:=fun z=>restMassTrueGraphLapse G (v z)
    let u:=fun z:SpaceModel=>Real.log (p (v z)+N z)
    let ξ:=fun (z:SpaceModel)(i:Ix3)=>G (v z) 0 i.succ
    let _X:=fun z:SpaceModel=>(actualRecoveryTrueProductShift G (v z)).ofLp
    x∈O → (∀z∈O,∀w:Tangent,w≠0→0<spinPhysicalQuadratic (h z) w) →
    (∀z∈O,0<p (v z)+N z ∧ (p (v z))^2-(N z)^2=d^2) →
    (∀i j:Ix3,readRealTwo B (v x) i.succ j.succ=0) → A (v x)=0 →
    (∀i,ContDiffOn ℝ ∞ (fun y=>W 0 y i) Ω) →
    (∀z∈Ω,dOne (dChartOne (fun y=>realToComplexSlot (W 0 y)) z)=registeredPrimitiveTheta U K 0 z) →
    let J:=actualSpinFrame (h x)
    EinsteinMaxwellAt G (readRealTwo B) (v x) ∧ J.transpose*actualRecoveryRotationHalfExterior ξ x*J=
        b x • (horizontalCurvatureMatrix (J.transpose *ᵥ actualRecoveryLogDifferentialAxis u x):SpinRealMatrix):=by
  intro U W G A B v V p b O h N u ξ X hx pos gap spatial first ws wc J
  obtain ⟨em,kill⟩:=kn_actual_on_any_genuine_canonical_primitive_its_true_single_remaining_Maxwell_field_pays_the_full_Einstein_equations_and_the_exact_original_Killing_exterior_without_a_new_Gauss_room_or_a_new_tetrad Ω g Er Φ F K P safe (v x) hx ws wc first
  obtain ⟨op,ns,_,_,_,_,sy,_⟩:=kn_actual_the_same_original_stationary_section_produces_smooth_h_u_b_lapse_mixed_momentum_and_raises_it_to_the_actual_shift Ω g Er Φ F K P safe t pos (fun z hz=>(gap z hz).1)
  have wt(z:E)(_hz:z∈Ω):W 0 z 0=1-registeredAngleD U (Real.pi/2) z:=rfl
  obtain ⟨conn,lor,sym,_,_⟩:=kn_actual_the_canonical_full_Levi_Civita_and_every_original_native_primitive_component_are_computed_from_the_true_old_rotating_chart Ω g Er Φ F K P safe (v x) hx (pos x hx)
  have det:0<(h x).det:=(rest_mass_actual_spacelike_written_block_has_adapted_frame G (v x) conn lor sym (pos x hx)).1
  have np:0<N x:=(rest_mass_true_graph_normal_really_future_and_unit G (v x) conn lor det).1
  have un:U (v x)≠0:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F K P _ hx (safe _ hx)
  obtain ⟨_,_,dual,_,skB⟩:=actual_recovery_prescribed_zero_angle_rotation_has_both_complex_duals Ω g Er Φ F K P (W 0) ws wt wc (v x) hx un
  have sk(i j:Ix4):readRealTwo B (v x) i j= -readRealTwo B (v x) j i:=by
    simpa only [readRealTwo,Complex.neg_re] using congrArg Complex.re (skB i j)
  obtain ⟨pd,_,phys⟩:=kn_actual_the_negative_real_and_signed_imaginary_gradients_of_the_reduced_source_potential_are_the_two_genuine_time_contractions Ω g Er Φ F K P (W 0) ws wt wc (v x) hx un
  have sl:HasFDerivAt v restSpatialToSpaceTime x:=rest_time_written_slice_hasFDerivAt t x
  have du:=kn_actual_the_same_positive_electric_mass_gap_already_determines_dp_on_every_horizontal_original_velocity (p∘v) N x d (pd.comp x sl.differentiableAt) ((ns.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)) np (gap x hx).1 ((op.eventually_mem hx).mono (fun w hw=>(gap w hw).2))
  have axes(i:Ix3):fderiv ℝ (p∘v) x (endUnitAxis i)=fderiv ℝ p (v x) (eAxis i.succ):=by
    rw [(pd.hasFDerivAt.comp x sl).fderiv]
    change fderiv ℝ p (v x) (restSpatialToSpaceTime (endUnitAxis i))=_
    rw [rest_spatial_to_true_axes]
  have row(i:Ix3):readRealTwo B (v x) 0 i.succ= -(N x)*fderiv ℝ u x (endUnitAxis i):=by
    rw [(phys i.succ).1,←axes,show fderiv ℝ (p∘v) x (endUnitAxis i)=N x*fderiv ℝ u x (endUnitAxis i) from du _]
    ring
  have rg:=kn_actual_the_entire_genuine_original_ADM_metric_is_the_unit_determinant_shear_of_its_actual_normal_lapse_and_spatial_metric G (v x) conn lor sym (pos x hx)
  have rb:readRealTwo B (v x)=actualRecoveryStaticElectricSlots (-(N x)) (fun i=>fderiv ℝ u x (endUnitAxis i)):=by
    ext i j
    refine Fin.cases (Fin.cases ?_ (fun k=>?_) j) (fun l=>Fin.cases ?_ (fun k=>?_) j) i
    · change readRealTwo B (v x) 0 0=0
      linarith only [sk 0 0]
    · exact row k
    · rw [sk,row];rfl
    · exact spatial l k
  obtain ⟨gs,_,_⟩:=actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart Ω g Er Φ F K P safe
  exact ⟨em,kn_actual_the_native_half_shift_exterior_is_the_same_original_magnetic_potential_times_the_actual_positive_fiber_rotation_of_the_electric_covector G B t x (h x) (N x) (V (v x)).re (b x) (X x) (actualRecoveryLogDifferentialAxis u x) np (sy x hx) (pos x hx) det (fun i=>((gs 0 i.succ).contDiffAt (P.ernst.isOpen.mem_nhds hx)).differentiableAt (by simp)) kill dual rg rb⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_on_any_genuine_canonical_primitive_its_true_single_remaining_Maxwell_field_pays_the_full_Einstein_equations_and_the_exact_original_Killing_exterior_without_a_new_Gauss_room_or_a_new_tetrad
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_genuine_Killing_exterior_of_the_original_chart_reads_the_same_electric_rotation_twoform_of_the_original_shift_on_the_full_spacelike_slice_without_changing_the_Dirac_frame
