import TOD2_FORWARD_KN_ACTUAL_THE_NATIVE_OLD_ERNST_CHART_ITSELF_PROJECTS_EVERY_EVENT_ONTO_THE_ZERO_TIME_SECTION_AND_ITS_ACTUAL_TRANSFORMED_METRIC_PHY_H23FDBCC28E_M104
import TOD2_FORWARD_KN_ACTUAL_THE_SPACELIKE_MINOR_AT_ONE_POINT_OPENS_A_TRUE_AMBIENT_GERM_OF_SMOOTH_LAPSE_FUTURE_UNIT_NORMAL_AND_ITS_EXACT_FULL_COVECTOR_LOWERING_M45
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic StationaryRicci StationaryRotation StationaryTransform StationaryPrimitive ChartCovariance PairedGeometry SpinClifford KNConverse
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000
local notation "E" => SpaceTimeModel

theorem kn_actual_one_original_Ernst_box_gives_joint_smoothness_of_its_own_zero_clock_spatial_metric_true_shift_and_measured_vertical_Maxwell_curvature_at_every_spacelike_event
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F K:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F K)
    (safe:∀z∈Ω,0<1+g z 0 0):
    let U:=originalU Er
    let t:=Real.pi/2
    let D:=registeredAngleD U t
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let G:=registeredAngleMetric g U (fun _=>w) t
    let SR:=actualRecoveryPrescribedNativeSpatialCurvature w U K
    let ι:=restTimeWrittenSlice 0
    let h:=fun y=>restMassPhysicalSpatialBlock G (ι y)
    let X:=fun y=>(actualRecoveryTrueProductShift G (ι y)).ofLp
    let Q:=fun y=>SR (ι y)
    ∀y,ι y∈Ω → (∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h y) v) →
      (∀i j,ContDiffAt ℝ ∞ (fun q=>h q i j) y) ∧ (∀i,ContDiffAt ℝ ∞ (fun q=>X q i) y) ∧
        (∀i j,ContDiffAt ℝ ∞ (fun q=>Q q i j) y) ∧ (h y).transpose=h y ∧ (Q y).transpose= -Q y:=by
  intro U t D w G SR ι h X Q y hy pos
  let z:=ι y
  have seq:ContDiff ℝ ∞ ι:=contDiff_const.add restSpatialToSpaceTime.contDiff
  have oo:=P.ernst.isOpen
  obtain ⟨gs,lor,conn⟩:=actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart Ω g Er Φ F K P safe
  have sym:(G z).transpose=G z:=actual_registered_metric_symmetry g U (fun _=>w) P.gSymm t z
  have pd:= (rest_mass_actual_spacelike_written_block_has_adapted_frame G z (conn z hy) (lor z hy) sym pos).1
  obtain ⟨sn,sl,_⟩:=kn_actual_a_single_original_positive_spatial_minor_gives_a_true_ambient_regular_lapse_and_fully_lowered_unit_normal_germ G Ω oo gs lor conn z hy pd
  have ws:∀i,ContDiffOn ℝ ∞ (fun z=>w z i) Ω:=(actual_recovery_original_Ernst_time_rows_and_the_three_spatial_curls_determine_the_entire_prescribed_primitive Ω g Er Φ F K P (fun a ha=>(safe a ha).ne')).1
  have jet(i j:Ix4):ContDiffAt ℝ ∞ (fun a=>chartPartial (fun b=>w b i) a j) z:=(((ws i).contDiffAt (oo.mem_nhds hy)).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  have us:ContDiffAt ℝ ∞ U z:=((actual_originalU_smooth_on Ω Er P.ernst.ernstSmooth) z hy).contDiffAt (oo.mem_nhds hy)
  have theta(i j:Ix4):ContDiffAt ℝ ∞ (fun a=>(registeredPrimitiveTheta U K 0 a i j).re) z:=
    Complex.reCLM.contDiff.contDiffAt.comp z (actual_registered_theta_smooth U K 0 z ∞ us
      (fun a b=>(P.ernst.Hsmooth a b z hy).contDiffAt (oo.mem_nhds hy)) i j).1
  refine ⟨fun i j=>((gs i.succ j.succ).contDiffAt (oo.mem_nhds hy)).comp y seq.contDiffAt,?_,?_,?_,?_⟩
  · intro i
    let proj:E→L[ℝ]ℝ:=PiLp.proj 2 (fun _:Ix4=>ℝ) i.succ
    have a:ContDiffAt ℝ ∞ (fun q=>restMassTrueGraphNormal G q i.succ) z:=proj.contDiff.contDiffAt.comp z sn
    exact (sl.neg.mul a).comp y seq.contDiffAt
  · intro i j
    exact (((jet j.succ i.succ).sub (jet i.succ j.succ)).sub (theta i.succ j.succ)).comp y seq.contDiffAt
  · ext i j
    exact congrFun (congrFun sym i.succ) j.succ
  · ext i j
    exact actual_recovery_the_native_prescribed_spatial_curvature_is_skew Ω g Er Φ F K P w z hy j i
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_original_Ernst_box_gives_joint_smoothness_of_its_own_zero_clock_spatial_metric_true_shift_and_measured_vertical_Maxwell_curvature_at_every_spacelike_event
