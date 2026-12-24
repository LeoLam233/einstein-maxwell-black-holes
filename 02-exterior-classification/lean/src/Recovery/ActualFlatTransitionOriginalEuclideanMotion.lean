import integration_tod3.SpinActualSpatialCoordinateConnection
import integration_tod3.SpinActualNativeNormalCurvatureSymmetry
import integration_tod3.RecoveryActualFlatKillingAffine
import integration_tod3.RecoveryActualOuterOrthogonalLimit

/-! A change between two flat readings of the SAME spatial metric is
the restriction of a single Euclidean motion on each connected overlap.
The germ proof does not use convexity, completeness, or injectivity on
the whole overlap. The derivative is the actual coordinate Jacobian. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford Tod4 PairedGeometry
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

theorem actual_recovery_euclidean_gram_det_unit (J : SpinRealMatrix)
    (gram : J.transpose*J=1) : IsUnit J.det := by
  have H := congrArg Matrix.det gram
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at H
  exact ⟨⟨J.det,J.det,H,H⟩,rfl⟩

theorem actual_recovery_euclidean_gram_true_orthogonal (L : SpaceModel→L[ℝ]SpaceModel)
    (gram : (actualSpatialTransferMatrix L).transpose*actualSpatialTransferMatrix L=1) :
    ∃ U : SpaceModel≃ₗᵢ[ℝ]SpaceModel, ∀ v,U v=L v := by
  let B := actualSpatialTransferMatrix L
  let E := actualNativeCoframeVector B
  have same (v : SpaceModel) : E v=L v := by
    apply PiLp.ext
    intro i
    have H := actual_spatial_transfer_vector (actualNativeCoframeVector B) v
    rw [actual_native_coframe_vector_writes_matrix] at H
    exact congrFun (H.symm.trans (actual_spatial_transfer_vector L v)) i
  have nrm (v : SpaceModel) : ‖L v‖=‖v‖ := by
    have P := actual_native_developing_coframe_local_isometry B 1 gram v v
    change endMatrixPair 1 (E v) (E v)=endMatrixPair 1 v v at P
    rw [same,actual_recovery_pair_unit_euclidean,actual_recovery_pair_unit_euclidean] at P
    nlinarith only [P,norm_nonneg (L v),norm_nonneg v]
  have Bbij := actual_native_developing_coframe_bijective B (actual_recovery_euclidean_gram_det_unit B gram)
  have eq : (E : SpaceModel→SpaceModel)=(L : SpaceModel→SpaceModel) := funext same
  change Function.Bijective (E : SpaceModel→SpaceModel) at Bbij
  rw [eq] at Bbij
  exact ⟨{ toLinearEquiv := LinearEquiv.ofBijective L.toLinearMap Bbij
           norm_map' := nrm },fun _=>rfl⟩

theorem actual_recovery_flat_transition_zero_true_Hessian
    (f : SpaceModel→SpaceModel) (x : SpaceModel) (hf : ContDiffAt ℝ 2 f x)
    (gram : ∀ᶠ y in 𝓝 x,(actualNativeSpatialJacobian f y).transpose*
      actualNativeSpatialJacobian f y=1) : fderiv ℝ (fderiv ℝ f) x=0 := by
  let J := actualNativeSpatialJacobian f
  let I : SpatialCov2 := fun _=>1
  have Γ (z : SpaceModel) (i : Ix3) : actualNativeSpinGamma I i z=0 := by
    apply actual_native_spin_normal_Gamma_zero
    intro j a b
    simp [I,normCutSpatialPartial]
  have det := actual_recovery_euclidean_gram_det_unit (J x) gram.self_of_nhds
  have pull : actualNativeSpatialMetricPull I f=ᶠ[𝓝 x] I := by
    filter_upwards [gram] with y H
    change (actualNativeSpatialJacobian f y).transpose*1*actualNativeSpatialJacobian f y=1
    rwa [mul_one]
  have zero (i : Ix3) : actualNativeSpinPartialMatrix J i x=0 := by
    have W := actual_native_spatial_Christoffel_chart_gauge I f x hf det (by simp [I])
      (by simp [I]) (fun _ _=>differentiableAt_const _) i
    rw [actual_native_spatial_Christoffel_germ pull i,Γ] at W
    have old : actualNativeSpatialOldConnection f I x i=0 := by
      simp [actualNativeSpatialOldConnection,Γ]
    change (0:SpinRealMatrix)=actualSpatialConnectionGauge (J x) (J x)⁻¹
      (actualNativeSpatialOldConnection f I x i) (actualNativeSpinPartialMatrix J i x) at W
    simp only [old,actualSpatialConnectionGauge,mul_zero,zero_mul,zero_add] at W
    have C := congrArg (fun Q : SpinRealMatrix=>J x*Q) W
    rw [mul_zero,←mul_assoc,Matrix.mul_nonsing_inv _ det,one_mul] at C
    exact C.symm
  have Xd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  apply actual_recovery_linear_map_zero_on_three_axes
  intro i
  apply actual_recovery_linear_map_zero_on_three_axes
  intro j
  apply PiLp.ext
  intro a
  let L : (SpaceModel→L[ℝ]SpaceModel)→L[ℝ]ℝ :=
    (PiLp.proj 2 (fun _ : Ix3=>ℝ) a).comp (ContinuousLinearMap.apply ℝ SpaceModel (endUnitAxis j))
  have D := (L.hasFDerivAt.comp x Xd.hasFDerivAt).fderiv
  have U := congrArg (fun Q : SpinRealMatrix=>Q a j) (zero i)
  change (fderiv ℝ (fun y=>actualSpatialTransferMatrix (fderiv ℝ f y) a j) x) (endUnitAxis i)=0 at U
  simp only [actual_spatial_transfer_axis] at U
  change fderiv ℝ (fun y=>fderiv ℝ f y (endUnitAxis j) a) x=L.comp (fderiv ℝ (fderiv ℝ f) x) at D
  rw [D] at U
  exact U

theorem actual_recovery_flat_transition_one_original_Euclidean_motion
    (f : SpaceModel→SpaceModel) (O : Set SpaceModel) (Oo : IsOpen O)
    (Oc : IsPreconnected O) (x₀ : SpaceModel) (xO : x₀∈O) (hf : ContDiffOn ℝ 2 f O)
    (gram : ∀ y∈O,(actualNativeSpatialJacobian f y).transpose*actualNativeSpatialJacobian f y=1) :
    ∃ U : SpaceModel≃ₗᵢ[ℝ]SpaceModel,∃ b : SpaceModel,
      (∀ v,U v=fderiv ℝ f x₀ v) ∧ ∀ x∈O,f x=U x+b := by
  let A := fderiv ℝ f x₀
  have D : ContDiffOn ℝ 1 (fderiv ℝ f) O := hf.fderiv_of_isOpen Oo (by norm_num)
  have DZ : O.EqOn (fderiv ℝ (fderiv ℝ f)) 0 := fun x hx=>
    actual_recovery_flat_transition_zero_true_Hessian f x ((hf x hx).contDiffAt (Oo.mem_nhds hx))
      ((Oo.eventually_mem hx).mono (fun y hy=>gram y hy))
  have G (x : SpaceModel) (hx : x∈O) : fderiv ℝ f x=A :=
    Oo.is_const_of_fderiv_eq_zero Oc (D.differentiableOn one_ne_zero) DZ hx xO
  obtain ⟨U,hU⟩ := actual_recovery_euclidean_gram_true_orthogonal A (gram x₀ xO)
  obtain ⟨b,hb⟩ := Oo.exists_eq_add_of_fderiv_eq Oc (hf.differentiableOn (by norm_num))
    A.differentiable.differentiableOn (fun x hx=>by rw [G x hx,A.fderiv])
  exact ⟨U,b,hU,fun x hx=>by rw [hU,hb hx]⟩

#print axioms actual_recovery_euclidean_gram_det_unit
#print axioms actual_recovery_euclidean_gram_true_orthogonal
#print axioms actual_recovery_flat_transition_zero_true_Hessian
#print axioms actual_recovery_flat_transition_one_original_Euclidean_motion
end
end EMClassification.Tod3.Recovery
