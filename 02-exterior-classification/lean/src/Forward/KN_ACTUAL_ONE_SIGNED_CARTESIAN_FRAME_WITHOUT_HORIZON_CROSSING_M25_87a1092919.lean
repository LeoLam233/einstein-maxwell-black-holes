import TOD2_FORWARD_KN_ACTUAL_ANY_NONOPPOSITE_ORTHOGONAL_SPHERE_CHORD_HAS_UNIFORM_POSITIVE_RADIAL_ROOM_M23

/-! Choose the sign frame on the very same limiting derivative and turn
the determinant fact into a uniform physical shell for all large radii. -/
namespace EMClassification.Tod3.Recovery
open Set Function Filter Metric SpinClifford PairedGeometry
open scoped Topology Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

theorem kn_actual_orthogonal_end_frame_can_be_joined_to_a_signed_diagonal_with_uniform_radial_price
    (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel) :
    ∃a b c:ℝ,(a=1∨a= -1) ∧ (b=1∨b= -1) ∧ (c=1∨c= -1) ∧
    let D:=actualNativeCoframeVector (knActualThreeCartesianSigns a b c)
    (∀x,‖D x‖=‖x‖) ∧ ∃δ>0,∀x:SpaceModel,∀s∈Icc (0:ℝ) 1,
      δ*‖x‖≤‖(1-s) • D x+s • A x‖ := by
  let T:=A.toContinuousLinearEquiv.toContinuousLinearMap
  let J:=actualSpatialTransferMatrix T
  obtain ⟨a,b,c,ha,hb,hc,K⟩:=kn_actual_every_cartesian_frame_has_a_signed_axis_choice_without_any_antipodal_direction J
  let Q:=knActualThreeCartesianSigns a b c
  let D:=actualNativeCoframeVector Q
  have sq {s:ℝ} (h:s=1∨s= -1):s*s=1:=by rcases h with rfl|rfl <;> norm_num
  have unit:Q*Q=1:=by
    unfold Q knActualThreeCartesianSigns
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal,sq ha,sq hb,sq hc]
  have sym:Q.transpose=Q:=by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have dn (x:SpaceModel):‖D x‖=‖x‖:=by
    have q:=actual_native_developing_coframe_local_isometry Q 1 (by rw [sym]; exact unit) x x
    rw [actual_recovery_pair_unit_euclidean,actual_recovery_pair_unit_euclidean] at q
    change ‖D x‖^2=‖x‖^2 at q
    nlinarith only [q,norm_nonneg (D x),norm_nonneg x]
  have test:IsUnit (Q+J).det:=by
    have s:Q*(Q+J)=1+Q*J:=by rw [Matrix.mul_add,unit]
    have d:IsUnit (Q*(Q+J)).det:=s.symm ▸ K
    rw [Matrix.det_mul] at d
    apply isUnit_iff_ne_zero.mpr
    intro z
    exact (isUnit_iff_ne_zero.mp d) (by rw [z,mul_zero])
  have inj (x:SpaceModel) (eq:D x+T x=0):x=0:=by
    let v:=fun i:Ix3=>x i
    have W:(Q+J).mulVec v=0:=by
      rw [Matrix.add_mulVec]
      have qt:=actual_spatial_transfer_vector D x
      rw [actual_native_coframe_vector_writes_matrix] at qt
      rw [qt,actual_spatial_transfer_vector T x]
      exact congrArg (fun y:SpaceModel=>WithLp.ofLp y) eq
    have iD:=Matrix.nonsing_inv_mul (Q+J) test
    have w: ((Q+J)⁻¹).mulVec ((Q+J).mulVec v)=0:=by rw [W,Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec,iD,Matrix.one_mulVec] at w
    exact PiLp.ext fun i=>congrFun w i
  exact ⟨a,b,c,ha,hb,hc,dn,kn_actual_two_nonopposite_orthogonal_frames_have_a_uniform_positive_chord_price D T dn A.norm_map inj⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_orthogonal_end_frame_can_be_joined_to_a_signed_diagonal_with_uniform_radial_price
