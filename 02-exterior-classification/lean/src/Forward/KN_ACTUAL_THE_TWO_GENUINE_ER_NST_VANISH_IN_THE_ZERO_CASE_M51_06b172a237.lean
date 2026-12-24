import TOD2_FORWARD_KN_ACTUAL_THE_OLD_KILLING_NORM_AND_BOTH_GENUINE_ERNST_SCALARS_PAY_THE_TRUE_SHIFT_LENGTH_AND_THE_ORIGINAL_ROTATION_CONSTANT_M51
import integration_tod3.RecoveryActualRotatingLengthSamePhysicalFields

/-! The constant in the rotating rigidity theorem is not an auxiliary
registration: it is 1-beta²-d² and is nonnegative. Vanishing forces both
b and the actual ADM shift to vanish, even before comparing to a model. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryTransform StationaryRicci ChartCovariance PairedGeometry StationaryRotation KNConverse
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4700000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_quadratic_length_in_the_positive_native_spin_triad_is_the_original_physical_spatial_shift_length
    (h:SpinRealMatrix) (X:SpaceModel) (ξ:Tangent) (sym:∀i j,h i j=h j i)
    (pos:∀v:Tangent,v≠0→0<spinPhysicalQuadratic h v) (lower:ξ=h *ᵥ X.ofLp):
    sq3 ((actualSpinFrame h).transpose *ᵥ ξ)=endMatrixPair h X X:=by
  have frame:=actual_recovery_same_g_inverse_pair_reads_true_frame h ξ ξ sym pos
  have up:h⁻¹ *ᵥ ξ=X.ofLp:=by
    rw [lower,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (actual_native_spin_h_det_unit h sym pos),Matrix.one_mulVec]
  change dot3 ((actualSpinFrame h).transpose *ᵥ ξ) ((actualSpinFrame h).transpose *ᵥ ξ)=_
  rw [frame,up,lower]
  change (∑i:Ix3,X i*(∑j:Ix3,h i j*X j))=∑i:Ix3,∑j:Ix3,h i j*X i*X j
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem kn_actual_the_original_scalar_constants_fix_the_same_triad_rotation_length_and_in_the_zero_case_annihilate_the_genuine_spatial_shift_and_imaginary_potential
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (safe:∀z∈Ω,0<1+g z 0 0) (y:E) (hy:y∈Ω) (β d:ℝ):
    let U:=originalU Er
    let D:=registeredAngleD U (Real.pi/2)
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let G:=registeredAngleMetric g U (fun _=>w) (Real.pi/2)
    let h:=restMassPhysicalSpatialBlock G y
    let X:=actualRecoveryTrueProductShift G y
    let N:=restMassTrueGraphLapse G y
    let V:=knActualOriginalReducedSecondPotential Er y
    let p:= -V.re
    let b:=V.im
    let ξ:=fun i:Ix3=>G y 0 i.succ
    let c:=1-β^2-d^2
    (∀v:Tangent,v≠0→0<spinPhysicalQuadratic h v) →
    Complex.normSq (Φ y/U y)=β^2 → p^2-N^2=d^2 →
    b^2+sq3 ((actualSpinFrame h).transpose *ᵥ ξ)=c ∧ 0≤c ∧ (c=0→b=0∧X=0):=by
  intro U D w G h X N V p b ξ c pos charge gap
  obtain ⟨_,_,balance⟩:=kn_actual_genuine_regular_Ernst_chart_identifies_the_length_of_the_original_shift_and_both_rotating_scalar_balances_without_an_external_norm_registration Ω g Er Φ F H P safe y hy pos
  obtain ⟨conn,lor,sy,_,_⟩:=kn_actual_the_canonical_full_Levi_Civita_and_every_original_native_primitive_component_are_computed_from_the_true_old_rotating_chart Ω g Er Φ F H P safe y hy pos
  have sh (i j:Ix3):h i j=h j i:=congrArg (fun Z:FourMatrix=>Z j.succ i.succ) sy
  have lower:ξ=h *ᵥ X.ofLp:=funext (fun i=>actual_recovery_the_true_mixed_metric_row_is_the_covariant_spatial_shift_at_every_node G y conn lor sy pos i)
  have eq:=kn_actual_the_quadratic_length_in_the_positive_native_spin_triad_is_the_original_physical_spatial_shift_length h X ξ sh pos lower
  change endMatrixPair h X X+b^2+Complex.normSq (Φ y/U y)+(p^2-N^2)=1 at balance
  rw [charge,gap] at balance
  have sum:b^2+sq3 ((actualSpinFrame h).transpose *ᵥ ξ)=c:=by rw [eq];dsimp only [c];linarith only [balance]
  have sn:=norm_sq3_nonneg ((actualSpinFrame h).transpose *ᵥ ξ)
  refine ⟨sum,by linarith only [sum,sn,sq_nonneg b],?_⟩
  intro zero
  have bz:b=0:=by nlinarith only [sum,zero,sn,sq_nonneg b]
  have xl:endMatrixPair h X X=0:=by linarith only [eq,sum,zero,sq_nonneg b,sn]
  have x0:X.ofLp=0:=by
    by_contra hn
    have hpos:0<endMatrixPair h X X:=pos X.ofLp hn
    linarith only [hpos,xl]
  refine ⟨bz,?_⟩
  apply PiLp.ext
  intro i
  exact congrFun x0 i

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_scalar_constants_fix_the_same_triad_rotation_length_and_in_the_zero_case_annihilate_the_genuine_spatial_shift_and_imaginary_potential
