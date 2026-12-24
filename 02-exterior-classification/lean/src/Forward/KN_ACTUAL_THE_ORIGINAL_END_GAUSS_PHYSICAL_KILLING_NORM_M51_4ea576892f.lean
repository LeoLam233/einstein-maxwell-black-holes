import TOD2_FORWARD_KN_ACTUAL_THE_TWO_GENUINE_ER_NST_CONSTANTS_FIX_THE_TRUE_PHYSICAL_SPIN_FRAME_ROTATION_NORM_AND_FORCE_BOTH_SHIFT_AND_B_TO_VANISH_IN_THE_ZERO_CASE_M51
import integration_tod3.RecoveryActualAxialElectricZeroAtSameInnerEnd

/-! Pointwise end anchoring in the real source chart, with its actual
u,X and old Killing square. It avoids registering two independent
orthonormal vector families along an inner sequence. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryTransform StationaryRicci ChartCovariance PairedGeometry StationaryRotation KNConverse
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4300000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_old_spacetime_Killing_length_and_its_measured_lapse_bound_the_same_native_axial_electric_scalar_before_choosing_any_fiber_frames_along_the_end
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (safe:∀z∈Ω,0<1+g z 0 0) (t:ℝ) (q:SpaceModel):
    let U:=originalU Er
    let D:=registeredAngleD U (Real.pi/2)
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let G:=registeredAngleMetric g U (fun _=>w) (Real.pi/2)
    let σ:=restTimeWrittenSlice t
    let h:=fun z=>restMassPhysicalSpatialBlock G (σ z)
    let X:=fun z:SpaceModel=>(actualRecoveryTrueProductShift G (σ z)).ofLp
    let N:=fun z=>restMassTrueGraphLapse G (σ z)
    let u:=fun z=>Real.log (-(knActualOriginalReducedSecondPotential Er (σ z)).re+N z)
    let f:=stationaryNorm (g (σ q)) stationTime
    σ q∈Ω → (∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h q) v) →
    (actualRecoveryAxialElectricRead u X q)^2 ≤ actualRecoveryElectricNormSquared h u q*(N q^2-f/D (σ q)):=by
  intro U D w G σ h X N u f hq pos
  obtain ⟨conn,lor,sy,_,_⟩:=kn_actual_the_canonical_full_Levi_Civita_and_every_original_native_primitive_component_are_computed_from_the_true_old_rotating_chart Ω g Er Φ F H P safe (σ q) hq pos
  have S (i j:Ix3):h q i j=h q j i:=congrArg (fun Z:FourMatrix=>Z j.succ i.succ) sy
  let J:=actualSpinFrame (h q)
  let e:=actualRecoveryLogDifferentialAxis u q
  let V:=actualRecoveryTrueProductShift G (σ q)
  let ξ: Tangent :=fun i:Ix3=>G (σ q) 0 i.succ
  have low:ξ=h q *ᵥ X q:=funext (fun i=>actual_recovery_the_true_mixed_metric_row_is_the_covariant_spatial_shift_at_every_node G (σ q) conn lor sy pos i)
  have dx:dot3 (J.transpose *ᵥ e) (J.transpose *ᵥ ξ)=actualRecoveryAxialElectricRead u X q:=by
    rw [actual_recovery_same_g_inverse_pair_reads_true_frame (h q) e ξ S pos,low]
    exact actual_recovery_lowered_true_shift_raised_du_pair (h q) e (X q) S pos
  have ee:=actual_recovery_electric_norm_is_same_h_read_in_orthonormal_frame h u q S pos
  have xx:sq3 (J.transpose *ᵥ ξ)=endMatrixPair (h q) V V:=
    kn_actual_the_quadratic_length_in_the_positive_native_spin_triad_is_the_original_physical_spatial_shift_length (h q) V ξ S pos low
  have base:=kn_actual_genuine_regular_Ernst_chart_identifies_the_length_of_the_original_shift_and_both_rotating_scalar_balances_without_an_external_norm_registration Ω g Er Φ F H P safe (σ q) hq pos
  calc
    _=(dot3 (J.transpose *ᵥ e) (J.transpose *ᵥ ξ))^2:=by rw [dx]
    _≤sq3 (J.transpose *ᵥ e)*sq3 (J.transpose *ᵥ ξ):=dotEuclidean_cauchy _ _
    _= _:=by rw [←ee,xx,base.1]

theorem kn_actual_a_constant_axial_value_on_the_selected_side_vanishes_from_the_native_scalar_Cauchy_price_along_one_actual_inner_approach
    (c:ℝ) (n f D W:ℕ→ℝ) (δ Q:ℝ) (d:0<δ) (_qq:0≤Q)
    (lower:∀k,δ≤D k) (price:∀k,0≤W k∧W k≤Q)
    (bound:∀k,c^2≤W k*(n k^2-f k/D k))
    (nl:Tendsto n atTop (𝓝 0)) (fl:Tendsto f atTop (𝓝 0)):c=0:=by
  have ub (k:ℕ):c^2≤Q*(n k^2+|f k|/δ):=by
    have dk:0<D k:=d.trans_le (lower k)
    have eq: -(f k/D k)≤|f k|/δ:=calc
      _=(-f k)/D k:=(neg_div _ _).symm
      _≤|f k|/D k:=div_le_div_of_nonneg_right (neg_le_abs _) dk.le
      _≤|f k|/δ:=div_le_div_of_nonneg_left (abs_nonneg _) d (lower k)
    have v:n k^2-f k/D k≤n k^2+|f k|/δ:=by linarith only [eq]
    exact (bound k).trans ((mul_le_mul_of_nonneg_left v (price k).1).trans
      (mul_le_mul_of_nonneg_right (price k).2 (add_nonneg (sq_nonneg _) (div_nonneg (abs_nonneg _) d.le))))
  have nz:Tendsto (fun k=>n k^2) atTop (𝓝 0):=by simpa using nl.pow 2
  have fz:Tendsto (fun k=>|f k|/δ) atTop (𝓝 0):=by simpa using fl.abs.div_const δ
  have l:Tendsto (fun k=>Q*(n k^2+|f k|/δ)) atTop (𝓝 0):=by simpa using (nz.add fz).const_mul Q
  have cz:c^2≤0:=le_of_tendsto_of_tendsto' tendsto_const_nhds l ub
  nlinarith only [cz,sq_nonneg c]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_old_spacetime_Killing_length_and_its_measured_lapse_bound_the_same_native_axial_electric_scalar_before_choosing_any_fiber_frames_along_the_end
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_constant_axial_value_on_the_selected_side_vanishes_from_the_native_scalar_Cauchy_price_along_one_actual_inner_approach
