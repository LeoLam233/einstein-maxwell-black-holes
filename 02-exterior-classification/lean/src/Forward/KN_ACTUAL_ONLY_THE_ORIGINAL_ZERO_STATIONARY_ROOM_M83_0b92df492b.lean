import TOD2_FORWARD_KN_ACTUAL_CLOSEDNESS_AND_THE_TRUE_TIME_CONTRACTION_OF_THE_ORIGINAL_COMPLEX_MAXWELL_FIELD_FORCE_STATIONARITY_OF_EACH_FIELD_AND_POTENTIAL_COMPONENT_THROUGH_THE_FULL_REAL_CONVEX_BOX_M81
import TOD2_FORWARD_KN_ACTUAL_THE_ONE_ZERO_SPIN_COST_ON_THE_TRUE_PHYSICAL_SECTION_PROPAGATES_TO_EVERY_ORIGINAL_STATIONARY_TRANSLATE_IN_ITS_NATIVE_GAUSS_ROOM_WITH_THE_SAME_MEASURED_FRAME_M81
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_ADM_ERNST_AND_SECOND_RADIAL_POTENTIAL_DESCEND_TO_THE_PHYSICAL_ORBIT_ON_EVERY_SECTION_AND_THEIR_OWN_HARMONIC_OUTER_TAIL_AUTOMATICALLY_ESCAPES_M73
import TOD2_FORWARD_KN_ACTUAL_THE_REGULAR_ORIGINAL_ERNST_WINDOW_MAKES_ALL_COMPONENTS_OF_ITS_CANONICAL_NATIVE_RANK_METRIC_STATIONARY_WITHOUT_A_NEW_KILLING_HYPOTHESIS_M43
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRicci ChartCovariance PairedGeometry StationaryRotation StationaryTransform StationaryPrimitive KNConverse EMClassification.PairedFlux
open scoped Topology Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_genuine_original_four_dimensional_rotation_chart_and_its_one_spatial_zero_spin_measurement_give_the_full_registered_Gauss_book_everywhere_in_that_same_chart
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (safe:∀z∈Ω,0<1+g z 0 0) (s:ℝ):
    let U:=originalU Er
    let D:=registeredAngleD U (Real.pi/2)
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let W:=fun _:ℝ=>w
    let G:=registeredAngleMetric g U W (Real.pi/2)
    let A:=registeredAngleFirst U Φ F H W (Real.pi/2)
    let B:=registeredAngleSecond U H W (Real.pi/2)
    let C:=actualRecoveryPrescribedNativeSpatialCurvature w U H
    let V₁:=fun z=>Φ z/U z
    let V₂:=knActualOriginalReducedSecondPotential Er
    (∀q:SpaceModel,restTimeWrittenSlice 0 q∈Ω→knActualFullyMeasuredPhysicalGaussAt G (readRealTwo A) (readRealTwo B) C s V₁ V₂ (restTimeWrittenSlice 0 q)) →
    ∀z∈Ω,knActualFullyMeasuredPhysicalGaussAt G (readRealTwo A) (readRealTwo B) C s V₁ V₂ z:=by
  intro U D w W G A B C V₁ V₂ cut
  have op:=P.ernst.isOpen
  obtain ⟨ps,Fst⟩:=kn_actual_the_original_closed_complex_Maxwell_form_and_its_genuine_electric_potential_are_stationary_on_the_entire_same_physical_chart_by_Cartans_formula Ω g Er Φ F H P
  have us:translationInvariantOn (eAxis 0) U Ω:=by
    intro t x hx ht
    change (1-Er (x+t • eAxis 0))/2=(1-Er x)/2
    rw [P.ernst.ernstStationary t x hx ht]
  have ddst:translationInvariantOn (eAxis 0) D Ω:=by
    intro t x hx ht
    change Complex.normSq (chiAngle _ _)=Complex.normSq (chiAngle _ _)
    rw [us t x hx ht]
  have wt(t:ℝ) (x:E) (hx:x∈Ω) (ht:x+t • eAxis 0∈Ω):w (x+t • eAxis 0)=w x:=by
    have gg:g (x+t • eAxis 0)=g x:=Matrix.ext (fun i j=>P.gStationary i j t x hx ht)
    change actualRecoveryNativeGaugeFromOldMetric g D (x+t • eAxis 0)=actualRecoveryNativeGaugeFromOldMetric g D x
    unfold actualRecoveryNativeGaugeFromOldMetric
    rw [ddst t x hx ht,gg]
  have ws(i:Ix4):translationInvariantOn (eAxis 0) (fun z=>w z i) Ω:=fun t x hx ht=>congrFun (wt t x hx ht) i
  have ds:ContDiffOn ℝ ∞ D Ω:=by
    have d:D=(fun y=>Complex.normSq (registeredPrimitiveChi U 0 y)):=actual_recovery_the_registered_zero_angle_metric_scale_is_the_original_real_primitive_scale U
    rw [d]
    intro y hy
    exact (actual_registered_theta_smooth U H 0 y ∞ (((actual_originalU_smooth_on Ω Er P.ernst.ernstSmooth) y hy).contDiffAt (op.mem_nhds hy))
      (fun a b=>(P.ernst.Hsmooth a b y hy).contDiffAt (op.mem_nhds hy)) 0 0).2.contDiffWithinAt
  have wd:=actual_recovery_the_prescribed_native_gauge_is_smooth_from_the_original_cartesian_slots g D Ω ds (P.gSmooth 0) (fun z hz=>(safe z hz).ne')
  have hg (t:ℝ) (x:E) (hx:x∈Ω) (ht:x+t • eAxis 0∈Ω):H (x+t • eAxis 0)=H x:=funext (fun i=>funext (fun j=>P.ernst.Hstationary i j t x hx ht))
  have ff(t:ℝ) (x:E) (hx:x∈Ω) (ht:x+t • eAxis 0∈Ω):F (x+t • eAxis 0)=F x:=funext (fun i=>funext (fun j=>Fst i j t x hx ht))
  have gd(t:ℝ) (x:E) (hx:x∈Ω) (ht:x+t • eAxis 0∈Ω):registeredAngleD U (Real.pi/2) (x+t • eAxis 0)=registeredAngleD U (Real.pi/2) x:=ddst t x hx ht
  have AS(i j:Ix4):translationInvariantOn (eAxis 0) (fun z=>readRealTwo A z i j) Ω:=by
    intro t x hx ht
    dsimp only [A,readRealTwo,registeredAngleFirst,rankScaledField,rankUnscaledField,W]
    rw [gd t x hx ht,us t x hx ht,wt t x hx ht,ff t x hx ht,hg t x hx ht,ps t x hx ht]
  have BS(i j:Ix4):translationInvariantOn (eAxis 0) (fun z=>readRealTwo B z i j) Ω:=by
    intro t x hx ht
    dsimp only [B,readRealTwo,registeredAngleSecond,rankScaledField,rankUnscaledField,W]
    rw [gd t x hx ht,us t x hx ht,wt t x hx ht,hg t x hx ht]
  have CS(i j:Ix3):translationInvariantOn (eAxis 0) (fun z=>C z i j) Ω:=by
    intro t x hx ht
    have jr(i j:Ix4):chartPartial (fun z=>w z j) (x+t • eAxis 0) i=chartPartial (fun z=>w z j) x i:=
      congrArg (fun L:E→L[ℝ]ℝ=>L (eAxis i)) (actual_translationInvariant_fderiv (eAxis 0) (fun z=>w z j) Ω op (ws j) ((wd j).differentiableOn (by simp)) t x hx ht)
    dsimp only [C,actualRecoveryPrescribedNativeSpatialCurvature,realExteriorChart,registeredPrimitiveTheta,thetaForm,registeredPrimitiveChi,scaleForm]
    rw [jr,jr,us t x hx ht,hg t x hx ht]
  have Vst:translationInvariantOn (eAxis 0) V₁ Ω:=fun t x hx ht=>congrArg₂ (fun z v:ℂ=>z/v) (ps t x hx ht) (us t x hx ht)
  have Wst:translationInvariantOn (eAxis 0) V₂ Ω:=fun t x hx ht=>congrArg knActualReducedErnstValueAt (P.ernst.ernstStationary t x hx ht)
  have gs:=(actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart Ω g Er Φ F H P safe).1
  have gt:=(kn_actual_every_coefficient_of_the_true_canonical_rotating_metric_is_stationary_on_the_same_original_chart Ω g Er Φ F H P safe).1
  have all:= (kn_actual_the_single_true_spatial_section_supplies_the_whole_stationary_Gauss_measurement_on_its_actual_open_tube_without_reapplying_a_spinor_equality_off_the_section Ω op G (readRealTwo A) (readRealTwo B) C V₁ V₂ s 0 (fun i j=>(gs i j).differentiableOn (by simp)) gt AS BS CS Vst Wst cut).2
  intro z hz
  apply all z
  refine ⟨hz,?_⟩
  have eq:restTimeWrittenSlice 0 (actualRecoveryProductSpace z)=gaugeTimeProjection (axisRead 0) (eAxis 0) z:=by
    rw [gaugeTimeProjection_slot]
    apply eq_sub_iff_add_eq.mpr
    change restTimeWrittenSlice 0 (actualRecoveryProductSpace z)+z 0 • eAxis 0=z
    simpa only [sub_zero] using kn_actual_every_spacetime_point_is_a_true_time_translate_of_its_projected_original_section 0 z
  change restTimeWrittenSlice 0 (actualRecoveryProductSpace z)∈Ω
  rw [eq]
  exact P.ernst.project z hz

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_genuine_original_four_dimensional_rotation_chart_and_its_one_spatial_zero_spin_measurement_give_the_full_registered_Gauss_book_everywhere_in_that_same_chart
