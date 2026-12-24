import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_PRESCRIBED_PRIMITIVE_IS_MINUS_D_TIMES_THE_COVARIANT_SHIFT_ON_THE_TRUE_ROTATING_SECTION_WITH_NO_METRIC_CONNECTION_OR_FORM_INPUT_M39
import TOD2_FORWARD_KN_ACTUAL_THE_REAL_RADIAL_AND_AXIAL_COORDINATES_ARE_THE_PARTS_OF_THE_SAME_REGISTERED_SECOND_POTENTIAL_AND_DETERMINE_U_EVEN_AT_ZERO_CHARGE_M39
import integration_tod3.RecoveryActualOriginalRotatingMaxwellCartanZeroInArbitraryChart

/-! On a genuinely spacelike original section, no separate smooth lapse,
electric/magnetic scalar, or raised shift registration is needed. Work
on the true positive-minor portion of the full ambient source before
restriction; the whole ambient chart need not be a spacelike foliation. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRicci StationaryTransform ChartCovariance PairedGeometry StationaryRotation StationaryPrimitive KNConverse
open scoped Topology Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_same_original_stationary_section_produces_smooth_h_u_b_lapse_mixed_momentum_and_raises_it_to_the_actual_shift
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (safe:∀z∈Ω,0<1+g z 0 0) (t:ℝ):
    let U:=originalU Er
    let D:=registeredAngleD U (Real.pi/2)
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let G:=registeredAngleMetric g U (fun _=>w) (Real.pi/2)
    let σ:=restTimeWrittenSlice t
    let S:=σ ⁻¹' Ω
    let h:=fun z=>restMassPhysicalSpatialBlock G (σ z)
    let N:=fun z=>restMassTrueGraphLapse G (σ z)
    let p:=fun z=> -(knActualOriginalReducedSecondPotential Er (σ z)).re
    let b:=fun z=>(knActualOriginalReducedSecondPotential Er (σ z)).im
    let u:=fun z=>Real.log (p z+N z)
    let ξ:=fun (z:SpaceModel) (i:Ix3)=>G (σ z) 0 i.succ
    let X:=fun z:SpaceModel=>(actualRecoveryTrueProductShift G (σ z)).ofLp
    (∀z∈S,∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h z) v) → (∀z∈S,0<p z+N z) →
      IsOpen S ∧ ContDiffOn ℝ ∞ N S ∧ ContDiffOn ℝ ∞ u S ∧ ContDiffOn ℝ ∞ b S ∧
        (∀i j,ContDiffOn ℝ ∞ (fun z=>h z i j) S) ∧ (∀i,ContDiffOn ℝ ∞ (fun z=>ξ z i) S) ∧
        (∀z∈S,∀i j,h z i j=h z j i) ∧ EqOn (actualNativeRaiseCovector h ξ) X S := by
  intro U D w G σ S h N p b u ξ X pos plus
  have ss:ContDiff ℝ ∞ σ:=contDiff_const.add restSpatialToSpaceTime.contDiff
  have op:IsOpen S:=P.ernst.isOpen.preimage ss.continuous
  have maps:MapsTo σ S Ω:=fun _ hz=>hz
  obtain ⟨gs,lor,conn⟩:=actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart Ω g Er Φ F H P safe
  have sy (y:E):(G y).transpose=G y:=actual_registered_metric_symmetry g U (fun _=>w) P.gSymm (Real.pi/2) y
  have det (z:SpaceModel) (hz:z∈S):0<(h z).det:=(rest_mass_actual_spacelike_written_block_has_adapted_frame G (σ z) (conn _ hz) (lor _ hz) (sy _) (pos z hz)).1
  let V₀:=knActualOriginalReducedSecondPotential Er
  have un (a:E) (ha:a∈Ω):U a≠0:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F H P a ha (safe a ha)
  have us:ContDiffOn ℝ ∞ U Ω:=by
    change ContDiffOn ℝ ∞ (fun z=>(1-Er z)/2) Ω
    exact (contDiffOn_const.sub P.ernst.ernstSmooth).div_const _
  have vs:ContDiffOn ℝ ∞ V₀ Ω:=by
    have eq:V₀=(fun z=> -(1-U z)/U z):=by
      funext z
      change -(sinAngle (Real.pi/2))*(1-U z)/chiAngle (U z) (Real.pi/2)=_
      rw [kn_sZero_actual_angle_uses_U,show sinAngle (Real.pi/2)=1 by simp [sinAngle],neg_one_mul]
    rw [eq]
    intro z hz
    have su:ContDiffAt ℝ ∞ U z:=us.contDiffAt (P.ernst.isOpen.mem_nhds hz)
    have nz:U z≠0:=un z hz
    have sc:ContDiffAt ℂ ∞ (fun k:ℂ=> -(1-k)/k) (U z):=by fun_prop (disch := assumption)
    exact ((sc.restrict_scalars ℝ).comp z su).contDiffWithinAt
  have vs':ContDiffOn ℝ ∞ (V₀∘σ) S:=vs.comp ss.contDiffOn maps
  have ps:ContDiffOn ℝ ∞ p S:=(Complex.reCLM.contDiff.comp_contDiffOn vs').neg
  have bs:ContDiffOn ℝ ∞ b S:=Complex.imCLM.contDiff.comp_contDiffOn vs'
  let V:Set E:=Ω∩{y|0<(restMassPhysicalSpatialBlock G y).det}
  have ns':ContDiffOn ℝ ∞ (restMassTrueGraphLapse G) V:=(rest_mass_true_graph_lapse_and_normal_smooth G V
    (fun i j=>(gs i j).mono (fun _ hy=>hy.1)) (fun y hy=>lor y hy.1) (fun _ hy=>hy.2)).1
  have ns:ContDiffOn ℝ ∞ N S:=ns'.comp ss.contDiffOn (fun z hz=>⟨hz,det z hz⟩)
  refine ⟨op,ns,(ps.add ns).log (fun z hz=>(plus z hz).ne'),bs,
    (fun i j=>(gs i.succ j.succ).comp ss.contDiffOn maps),(fun i=>(gs 0 i.succ).comp ss.contDiffOn maps),?_,?_⟩
  · intro z _ i j
    exact congrFun (congrFun (sy (σ z)) j.succ) i.succ
  · intro z hz
    have low:ξ z=h z *ᵥ X z:=by
      funext i
      exact actual_recovery_the_true_mixed_metric_row_is_the_covariant_spatial_shift_at_every_node G (σ z)
        (conn _ hz) (lor _ hz) (sy _) (pos z hz) i
    change (h z)⁻¹ *ᵥ ξ z=X z
    rw [low,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det z hz).ne'),Matrix.one_mulVec]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_original_stationary_section_produces_smooth_h_u_b_lapse_mixed_momentum_and_raises_it_to_the_actual_shift
