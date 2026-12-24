import integration_tod3.RecoveryActualRoundAxisAlignment
import integration_tod3.RecoveryActualRoundAngularChart
import integration_tod3.RecoveryActualSignedAxialMaxwellThroughChart
import integration_tod3.RecoveryActualOuterOrthogonalLimit

/-! A proper (not reflected) developed frame chooses a≥0 with X=-a∂φ.
It fixes simultaneously the axial height b=-a cos θ, both true
polar tangents and the regular axis. The zero-rotation case uses
the same construction. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

theorem kn_actual_the_same_proper_counterrotated_frame_realizes_the_original_signed_axis_height_and_true_azimuthal_field
    (v:V3):
    ∃(a:ℝ) (R:SpaceModel≃ₗᵢ[ℝ]SpaceModel),0≤a ∧ a^2=sq3 v ∧
      (actualSpatialTransferMatrix R.toContinuousLinearEquiv.toContinuousLinearMap).det=1 ∧
      ∀θ φ:ℝ,let n:=(R (WithLp.toLp 2 (actualRoundAngularPoint θ φ))).ofLp
        cross3 v n=(R (WithLp.toLp 2 ((-a) • actualRoundAngularPhi θ φ))).ofLp ∧ dot3 v n= -a*Real.cos θ := by
  obtain ⟨a,B,a0,sz,orth,orient,axis⟩:=actual_round_one_proper_axis_rotation (-v)
  let L:=actualNativeCoframeVector B
  have norm (t:SpaceModel):‖L t‖=‖t‖:=by
    have eq:=actual_native_developing_coframe_local_isometry B 1 orth t t
    rw [actual_recovery_pair_unit_euclidean,actual_recovery_pair_unit_euclidean] at eq
    nlinarith only [eq,norm_nonneg (L t),norm_nonneg t]
  have bi:Bijective L:=actual_native_developing_coframe_bijective B (by rw [orient];exact isUnit_one)
  let R:SpaceModel≃ₗᵢ[ℝ]SpaceModel:={toLinearEquiv:=LinearEquiv.ofBijective L.toLinearMap bi,norm_map':=norm}
  have funR:R.toContinuousLinearEquiv.toContinuousLinearMap=L:=by ext t i;rfl
  have read (t:V3):(R (WithLp.toLp 2 t)).ofLp=B.mulVec t:=by
    funext i
    have e:=congrFun (actual_spatial_transfer_vector L (WithLp.toLp 2 t)) i
    rw [show actualSpatialTransferMatrix L=B from actual_native_coframe_vector_writes_matrix B] at e
    exact e.symm
  let north:V3:=![0,0,-a]
  have reg:B.mulVec north=v:=by
    funext i
    have e:=axis i
    change -v i=a*B i 2 at e
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,north,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,mul_zero,zero_add]
    change B i 2 * (-a)=v i
    linarith only [e,mul_neg (B i 2) a,mul_comm (B i 2) a]
  have ut:IsUnit B.transpose.det:=by rw [Matrix.det_transpose,orient];exact isUnit_one
  have inj:Injective B.transpose.mulVec:=Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr ut)
  have cov (t:V3):cross3 v (B.mulVec t)=B.mulVec (cross3 north t):=by
    apply inj
    rw [←reg,actual_recovery_cross_two_vectors_oriented_chart,orient,one_smul,Matrix.mulVec_mulVec,orth,Matrix.one_mulVec]
  have adj (T:SpinRealMatrix) (b c:V3):dot3 (T.mulVec b) c=dot3 b (T.transpose.mulVec c):=by
    simp [dot3,Matrix.mulVec,dotProduct,Fin.sum_univ_three];ring
  have pair (t:V3):dot3 v (B.mulVec t)=dot3 north t:=by
    rw [←reg,adj,Matrix.mulVec_mulVec,orth,Matrix.one_mulVec]
  have sq:sq3 (-v)=sq3 v:=by simp [sq3,dot3]
  refine ⟨a,R,a0,sz.trans sq,?_,?_⟩
  · rw [funR,show actualSpatialTransferMatrix L=B from actual_native_coframe_vector_writes_matrix B,orient]
  · intro θ φ n
    change cross3 v (R (WithLp.toLp 2 (actualRoundAngularPoint θ φ))).ofLp=_ ∧
      dot3 v (R (WithLp.toLp 2 (actualRoundAngularPoint θ φ))).ofLp=_
    rw [read,read,cov,pair]
    exact ⟨congrArg B.mulVec (actual_round_shift_same_angular_basis (-a) θ φ),actual_round_axis_height_in_oriented_chart (-a) θ φ⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_proper_counterrotated_frame_realizes_the_original_signed_axis_height_and_true_azimuthal_field
