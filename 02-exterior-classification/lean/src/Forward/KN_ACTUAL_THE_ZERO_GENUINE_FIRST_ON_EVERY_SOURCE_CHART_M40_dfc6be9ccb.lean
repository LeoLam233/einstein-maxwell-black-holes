import integration_tod3.RecoveryActualPrescribedTrueProductRotation
import TOD2_FORWARD_KN_ACTUAL_ROTATING_SOURCE_SECOND_POTENTIAL_AND_THE_TRUE_PURE_ELECTRIC_WEDGE_FORCE_EVERY_RADIAL_ROW_WITHOUT_SETTING_THE_PHYSICAL_SHIFT_TO_ZERO_M38

/-! At s=0, i_T F'_1=d(Phi/U). A zero first physical field hence fixes
Phi/U on actual source boxes. Over their connected union one marked far
sequence selects the complex constant and consequently the real mass-scaled
charge parameter. No convergence of the source coordinates is required. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 StationaryTransform StationaryRicci StationaryRotation SpinClifford
  RestHarmonic PairedGeometry KNConverse ChartCovariance
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3700000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_first_true_stationary_contraction_makes_the_original_potential_ratio_constant_on_each_genuine_source_box
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (w:E→StationaryTransform.V4) (ws:∀i,ContDiffOn ℝ ∞ (fun z=>w z i) Ω)
    (wt:∀z∈Ω,w z 0=1-registeredAngleD (originalU Er) (Real.pi/2) z)
    (wc:∀z∈Ω,dOne (dChartOne (fun v=>realToComplexSlot (w v)) z)=registeredPrimitiveTheta (originalU Er) H 0 z)
    (un:∀z∈Ω,originalU Er z≠0)
    (van:∀z∈Ω,registeredAngleFirst (originalU Er) Φ F H (fun _=>w) (Real.pi/2) z=0):
    ∀x∈Ω,∀y∈Ω,Φ x/originalU Er x=Φ y/originalU Er y := by
  let U:=originalU Er
  let f:=fun z=>Φ z/U z
  have ed (z:E) (hz:z∈Ω):DifferentiableAt ℝ Er z:=(P.ernst.ernstSmooth.contDiffAt (P.ernst.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have d (z:E) (hz:z∈Ω):DifferentiableAt ℝ f z:=by
    have ud:DifferentiableAt ℝ U z:=by
      change DifferentiableAt ℝ (fun a:E=>(1-Er a)/2) z
      have h:=ed z hz
      fun_prop
    have pd:DifferentiableAt ℝ Φ z:=(P.phiSmooth.contDiffAt (P.ernst.isOpen.mem_nhds hz)).differentiableAt (by simp)
    have nz:U z≠0:=un z hz
    have ci:DifferentiableAt ℂ (fun k:ℂ=>k⁻¹) (U z):=by fun_prop (disch := assumption)
    have inv:DifferentiableAt ℝ (fun y=> (U y)⁻¹) z:=(ci.restrictScalars ℝ).comp z ud
    rw [show f=Φ*(fun y:E=>(U y)⁻¹) from funext (fun y=>div_eq_mul_inv _ _)]
    exact pd.mul inv
  have zero (z:E) (hz:z∈Ω):fderiv ℝ f z=0:=by
    obtain ⟨phys,_,_⟩:=actual_recovery_prescribed_zero_angle_rotation_has_both_complex_duals Ω g Er Φ F H P w ws wt wc z hz (un z hz)
    have read:=phys.2.1
    change iTwo (realToComplexSlot stationTime) (registeredAngleFirst U Φ F H (fun _=>w) (Real.pi/2) z)=
      chartPotentialOne (fun v=>Φ v/chiAngle (U v) (Real.pi/2)) z at read
    rw [show (fun v:E=>Φ v/chiAngle (U v) (Real.pi/2))=f from funext (fun v=>by change _=Φ v/U v;rw [kn_sZero_actual_angle_uses_U]),van z hz] at read
    have axis (i:Ix4):fderiv ℝ f z (eAxis i)=0:=by
      have h:=(congrFun read i).symm
      simpa [iTwo,chartPotentialOne,dSlot] using h
    ext v
    rw [←sum_smul_eAxis v,map_sum]
    simp only [map_smul,axis,smul_zero,Finset.sum_const_zero,zero_apply]
  intro x hx y hy
  exact P.ernst.isOpen.is_const_of_fderiv_eq_zero P.ernst.convex.isPreconnected (fun z hz=>(d z hz).differentiableWithinAt) zero hx hy

theorem kn_actual_a_single_original_ADM_end_ratio_limit_fixes_the_same_electromagnetic_parameter_on_all_other_native_ends
    {B:Type*} [TopologicalSpace B] (W:Set B) (conn:IsPreconnected W) (Φ U:B→ℂ) (un:∀x∈W,U x≠0)
    (boxes:∀x:W,∀ᶠ y:W in 𝓝 x,Φ y/U y=Φ x/U x)
    (outer:ℕ→W) (β:ℝ) (lim:Tendsto (fun n=>Φ (outer n)/U (outer n)) atTop (𝓝 (β:ℂ))):
    ∀x∈W,Φ x=(β:ℂ)*U x := by
  let _:PreconnectedSpace W:=isPreconnected_iff_preconnectedSpace.mp conn
  let f:=fun x:W=>Φ x/U x
  have L:IsLocallyConstant f:=(IsLocallyConstant.iff_eventually_eq f).mpr boxes
  intro x hx
  let a:W:=⟨x,hx⟩
  have c: (fun n=>Φ (outer n)/U (outer n))=(fun _:ℕ=>f a):=funext (fun n=>L.apply_eq_of_preconnectedSpace (outer n) a)
  rw [c] at lim
  have eq:f a=(β:ℂ):=tendsto_nhds_unique tendsto_const_nhds lim
  exact (div_eq_iff (un x hx)).mp eq

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_first_true_stationary_contraction_makes_the_original_potential_ratio_constant_on_each_genuine_source_box
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_single_original_ADM_end_ratio_limit_fixes_the_same_electromagnetic_parameter_on_all_other_native_ends
