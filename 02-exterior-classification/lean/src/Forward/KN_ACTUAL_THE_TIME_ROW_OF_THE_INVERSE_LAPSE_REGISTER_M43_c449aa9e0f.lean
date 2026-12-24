import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_PRESCRIBED_PRIMITIVE_IS_MINUS_D_TIMES_THE_COVARIANT_SHIFT_ON_THE_TRUE_ROTATING_SECTION_WITH_NO_METRIC_CONNECTION_OR_FORM_INPUT_M39

/-! The proof uses (g inverse)g=1 on the original spatial columns.
It does not postulate an ADM inverse or normalize a sign by hand. -/
namespace EMClassification.Tod3.Recovery
open Set Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRicci StationaryTransform ChartCovariance PairedGeometry
open scoped Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

theorem kn_actual_every_mixed_entry_of_the_true_inverse_metric_is_minus_its_00_entry_times_the_actual_shift
    (G:Cov2) (y:SpaceTimeModel) (c:MetricConnectionAt G y) (lor:(G y).det<0) (sy:(G y).transpose=G y)
    (pos:∀v:Tangent,v≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G y) v):
    let X:=actualRecoveryTrueProductShift G y
    ∀i:Ix3,(G y)⁻¹ 0 i.succ= -((G y)⁻¹ 0 0)*X i := by
  intro X
  let g:=G y
  let h:=restMassPhysicalSpatialBlock G y
  let ξ:Tangent:=fun i=>g 0 i.succ
  let Q:=g⁻¹
  let b:Tangent:=fun i=>Q 0 i.succ
  have hi:IsUnit h.det:=isUnit_iff_ne_zero.mpr (rest_mass_actual_spacelike_written_block_has_adapted_frame G y c lor sy pos).1.ne'
  have lo:ξ=h *ᵥ X.ofLp:=by
    funext i
    exact actual_recovery_the_true_mixed_metric_row_is_the_covariant_spatial_shift_at_every_node G y c lor sy pos i
  have inv:Q*g=1:=Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr lor.ne)
  have eq:h *ᵥ b= -(Q 0 0) • ξ:=by
    funext i
    have e:=congrFun (congrFun inv 0) i.succ
    rw [Matrix.mul_apply,Fin.sum_univ_succ,show (1:FourMatrix) 0 i.succ=0 by simp [Ne.symm (Fin.succ_ne_zero i)]] at e
    change (∑k:Ix3,h i k*b k)= -(Q 0 0)*ξ i
    have swap:(∑k:Ix3,h i k*b k)=∑k:Ix3,Q 0 k.succ*g k.succ i.succ:=by
      apply Finset.sum_congr rfl
      intro k _
      change g i.succ k.succ*Q 0 k.succ=_
      rw [show g i.succ k.succ=g k.succ i.succ from congrFun (congrFun sy k.succ) i.succ,mul_comm]
    rw [swap]
    change Q 0 0*ξ i+_=0 at e
    linarith only [e]
  have eq':h *ᵥ b=h *ᵥ (-(Q 0 0) • X.ofLp):=by rw [Matrix.mulVec_smul,←lo,eq]
  have canc:=congrArg (fun v:Tangent=>h⁻¹ *ᵥ v) eq'
  change h⁻¹ *ᵥ (h *ᵥ b)=h⁻¹ *ᵥ (h *ᵥ (-(Q 0 0) • X.ofLp)) at canc
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hi,Matrix.one_mulVec,Matrix.one_mulVec] at canc
  exact fun i=>congrFun canc i

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_every_mixed_entry_of_the_true_inverse_metric_is_minus_its_00_entry_times_the_actual_shift
