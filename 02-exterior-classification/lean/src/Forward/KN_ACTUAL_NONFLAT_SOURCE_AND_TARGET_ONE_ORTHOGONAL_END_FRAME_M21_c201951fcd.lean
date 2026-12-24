import TOD2_FORWARD_KN_ACTUAL_NONFLAT_TARGET_CHRISTOFFEL_GIVES_THE_TRUE_HESSIAN_WITH_BOTH_CONNECTIONS_M18
import integration_tod3.RecoveryActualUnmarkedOuterDevelopmentFromSameGram

/-! The target of a KN development is not flat at any finite radius.
Its actual source and target metrics have Euclidean limits instead.
Their common physical Gram determines the same limiting orthogonal
map for all directions and a bounded position error. -/
namespace EMClassification.Tod3.Recovery
open Set Function Filter SpinClifford PairedGeometry
open scoped Topology BigOperators ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

theorem kn_actual_two_physical_Gram_limits_force_the_cartesian_derivative_limit_to_be_orthogonal
    (Y:SpaceModel→SpaceModel) (z:ℝ→SpaceModel) (h b:SpatialCov2) (L:SpaceModel→L[ℝ]SpaceModel)
    (lim:Tendsto (fun t=>fderiv ℝ Y (z t)) atTop (𝓝 L))
    (src:∀i j,Tendsto (fun t=>h (z t) i j) atTop (𝓝 ((1:SpinRealMatrix) i j)))
    (tgt:∀i j,Tendsto (fun t=>b (Y (z t)) i j) atTop (𝓝 ((1:SpinRealMatrix) i j)))
    (pull:∀ᶠ t in atTop,actualNativeSpatialMetricPull b Y (z t)=h (z t)) :
    ∃A:SpaceModel≃ₗᵢ[ℝ]SpaceModel,∀ v,A v=L v := by
  let J:=fun t:ℝ=>actualNativeSpatialJacobian Y (z t)
  let Q:=actualSpatialTransferMatrix L
  have jc (i j:Ix3):Tendsto (fun t=>J t i j) atTop (𝓝 (Q i j)):=by
    simp only [J,Q,actualNativeSpatialJacobian,actual_spatial_transfer_axis]
    let eval:=ContinuousLinearMap.apply ℝ SpaceModel (endUnitAxis j)
    exact ((EuclideanSpace.proj i).continuous.tendsto _).comp ((eval.continuous.tendsto _).comp lim)
  have ij:Tendsto J atTop (𝓝 Q):=tendsto_pi_nhds.2 fun i=>tendsto_pi_nhds.2 fun j=>jc i j
  have ji:Tendsto (fun t=>(J t).transpose) atTop (𝓝 Q.transpose):=tendsto_pi_nhds.2 fun i=>tendsto_pi_nhds.2 fun j=>jc j i
  have β:Tendsto (fun t=>b (Y (z t))) atTop (𝓝 1):=tendsto_pi_nhds.2 fun i=>tendsto_pi_nhds.2 fun j=>tgt i j
  have η:Tendsto (fun t=>h (z t)) atTop (𝓝 1):=tendsto_pi_nhds.2 fun i=>tendsto_pi_nhds.2 fun j=>src i j
  have both:Tendsto (fun t=>(J t).transpose*b (Y (z t))*J t) atTop (𝓝 (Q.transpose*1*Q)) := (ji.mul β).mul ij
  have orth:Q.transpose*Q=1:=by
    simpa only [mul_one] using tendsto_nhds_unique both (η.congr' (pull.mono (fun _ e=>e.symm)))
  have flat:Tendsto (fun t=>(J t).transpose*J t) atTop (𝓝 1):=orth ▸ ji.mul ij
  apply actual_recovery_true_orthogonal_cartesian_limit (fun t=>fderiv ℝ Y (z t)) L (fun t=>(J t).transpose*J t) lim
  · intro i j
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp flat i) j
  · exact Eventually.of_forall (fun t v=>actual_recovery_unmarked_Gram_reads_norm_on_true_vectors Y (z t) _ rfl v)

theorem kn_actual_nonflat_original_development_has_a_single_orthogonal_frame_with_bounded_displacement
    (R C:ℝ) (R0:0<R) (C0:0≤C) (h b:SpatialCov2) (Y:SpaceModel→SpaceModel)
    (Ys:ContDiffOn ℝ 2 Y {x|R<‖x‖})
    (Hess:∀x,R<‖x‖→‖fderiv ℝ (fderiv ℝ Y) x‖≤C*‖x‖^(-(5/2):ℝ))
    (pull:∀x,R<‖x‖→actualNativeSpatialMetricPull b Y x=h x)
    (src:∀i j,Tendsto (fun t:ℝ=>h (t • endUnitAxis 0) i j) atTop (𝓝 ((1:SpinRealMatrix) i j)))
    (tgt:∀i j,Tendsto (fun t:ℝ=>b (Y (t • endUnitAxis 0)) i j) atTop (𝓝 ((1:SpinRealMatrix) i j))) :
    ∃(A:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (B M:ℝ),0≤B ∧ 0≤M ∧ ∀x,4*R+2≤‖x‖→
      ‖fderiv ℝ Y x-A.toContinuousLinearEquiv.toContinuousLinearMap‖≤B*‖x‖^(-(3/2):ℝ) ∧ ‖Y x-A x‖≤M := by
  let U:Set SpaceModel:={x|R<‖x‖}
  have O:IsOpen U:=isOpen_lt continuous_const continuous_norm
  have Yd:ContDiffOn ℝ 1 (fderiv ℝ Y) U:=Ys.fderiv_of_isOpen O (by norm_num)
  obtain ⟨L,lim,tail⟩:=actual_recovery_common_cartesian_limit (fderiv ℝ Y) R C R0 C0 Yd Hess
  have ray:∀ᶠ t:ℝ in atTop,actualNativeSpatialMetricPull b Y (t • endUnitAxis 0)=h (t • endUnitAxis 0):=by
    filter_upwards [eventually_gt_atTop R] with t h
    apply pull
    rwa [norm_smul,Real.norm_of_nonneg (R0.trans h).le,actual_recovery_end_axis_norm,mul_one]
  obtain ⟨A,ag⟩:=kn_actual_two_physical_Gram_limits_force_the_cartesian_derivative_limit_to_be_orthogonal Y
    (fun t:ℝ=>t • endUnitAxis 0) h b L lim src tgt ray
  let B:=4*C*(4:ℝ)^(5/2:ℝ)+(2/3)*C
  have B0:0≤B:=by unfold B;positivity
  have ae:A.toContinuousLinearEquiv.toContinuousLinearMap=L:=ContinuousLinearMap.ext ag
  let S:=4*R+1
  have S0:0<S:=by unfold S;positivity
  have sy:ContDiffOn ℝ 1 Y {x|S<‖x‖}:=(Ys.of_le (by norm_num)).mono fun x hx=>by
    change S<‖x‖ at hx
    change R<‖x‖
    unfold S at hx
    linarith only [R0,hx]
  obtain ⟨M,M0,aff⟩:=actual_recovery_written_affine_error Y L S B S0 B0 sy (fun x hx=>tail x hx.le)
  refine ⟨A,B,M,B0,M0,?_⟩
  intro x hx
  refine ⟨ae ▸ tail x (by linarith only [hx]),?_⟩
  rw [ag x]
  exact aff x (by unfold S;linarith only [hx])

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_two_physical_Gram_limits_force_the_cartesian_derivative_limit_to_be_orthogonal
#print axioms EMClassification.Tod3.Recovery.kn_actual_nonflat_original_development_has_a_single_orthogonal_frame_with_bounded_displacement
