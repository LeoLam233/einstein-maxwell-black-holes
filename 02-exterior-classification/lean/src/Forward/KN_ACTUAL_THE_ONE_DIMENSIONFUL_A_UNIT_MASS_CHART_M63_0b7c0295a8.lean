import integration_tod3.RecoveryActualConformalKillingCovector
import integration_tod3.RecoveryActualRotationFlatKillingGerm
import integration_tod3.RecoveryActualDevelopingDifferential
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford PairedGeometry SpatialChartCovariance
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000

theorem kn_actual_raising_the_same_conformal_original_mixed_oneform_in_the_true_Euclidean_development_transports_the_unscaled_physical_vector_and_its_radial_orthogonality
    (f:SpaceModel→SpaceModel) (z c:SpaceModel) (μ:ℝ) (X Z:SpaceModel→SpaceModel)
    (h:SpatialCov2) (ξ:SpaceModel→Tangent) (u:SpaceModel→ℝ)
    (fd:DifferentiableAt ℝ f z) (ud:DifferentiableAt ℝ u (f z))
    (isom:actualCoordinatePull f (actualRecoveryMetric h u) z=1)
    (low:ξ (f z)=h (f z) *ᵥ (X (f z)).ofLp)
    (actual:(Z z).ofLp=actualRecoveryCovectorPull f (actualRecoveryConformalCovector u ξ) z)
    (rad:∀ᶠ y in 𝓝 z,‖y-c‖=μ*Real.exp (u (f y)))
    (xu:fderiv ℝ u (f z) (X (f z))=0):
    fderiv ℝ f z (Z z)=X (f z) ∧ inner ℝ (z-c) (Z z)=0:=by
  let J:=actualChartJacobian f z
  let G:=actualRecoveryMetric h u (f z)
  have metric:J.transpose*G*J=1:=isom
  have det:=congrArg Matrix.det metric
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at det
  have uj:IsUnit J.det:=isUnit_iff_ne_zero.mpr (fun f0=>by rw [f0,zero_mul,mul_zero] at det;exact zero_ne_one det)
  have adj:J.transpose*G=J⁻¹:=by
    calc
      _=(J.transpose*G*J)*J⁻¹:=by rw [mul_assoc (J.transpose*G),Matrix.mul_nonsing_inv _ uj,mul_one]
      _=J⁻¹:=by rw [metric,one_mul]
  have ex:Real.exp (2*u (f z))=Real.exp (u (f z))^2:=by rw [two_mul,Real.exp_add,pow_two]
  have cf:actualRecoveryConformalCovector u ξ (f z)=G *ᵥ (X (f z)).ofLp:=by
    change Real.exp (2*u (f z)) • ξ (f z)=((Real.exp (u (f z)))^2 • h (f z)) *ᵥ (X (f z)).ofLp
    rw [low,ex,Matrix.smul_mulVec]
  have zv:(Z z).ofLp=J⁻¹ *ᵥ (X (f z)).ofLp:=by
    change (Z z).ofLp=J.transpose *ᵥ actualRecoveryConformalCovector u ξ (f z) at actual
    rw [cf,Matrix.mulVec_mulVec,adj] at actual
    exact actual
  have tj:J=actualSpatialTransferMatrix (fderiv ℝ f z):=by
    ext i j
    dsimp only [J]
    rw [actual_axis_jacobian f z fd,actual_spatial_transfer_axis]
  have ye:(fderiv ℝ f z (Z z)).ofLp=(X (f z)).ofLp:=by
    have ty:actualSpatialTransferMatrix (fderiv ℝ f z) *ᵥ (Z z).ofLp=(fderiv ℝ f z (Z z)).ofLp:=actual_spatial_transfer_vector _ _
    rw [←ty,←tj,zv,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ uj,Matrix.one_mulVec]
  have y:fderiv ℝ f z (Z z)=X (f z):=by ext i;exact congrFun ye i
  refine ⟨y,?_⟩
  let F:=fun a:ℝ=>(μ*Real.exp a)^2
  have ds:DifferentiableAt ℝ F (u (f z)):=by dsimp only [F];fun_prop
  have flat:fderiv ℝ (F∘(u∘f)) z (Z z)=0:=by
    rw [fderiv_comp z ds (ud.comp z fd),ContinuousLinearMap.comp_apply,fderiv_comp z ud fd,ContinuousLinearMap.comp_apply,y,xu,map_zero]
  have eg:(fun v:SpaceModel=>‖v-c‖^2)=ᶠ[𝓝 z](F∘(u∘f)):=rad.mono (fun v hv=>by change ‖v-c‖^2=(μ*Real.exp (u (f v)))^2;rw [hv])
  have der:fderiv ℝ (fun v:SpaceModel=>‖v-c‖^2) z=2 • (innerSL ℝ (z-c)).comp (ContinuousLinearMap.id ℝ SpaceModel):=
    ((hasFDerivAt_id (𝕜:=ℝ) z).sub_const c).norm_sq.fderiv
  have b:=congrArg (fun L:SpaceModel→L[ℝ]ℝ=>L (Z z)) (eg.fderiv_eq.symm.trans der)
  change fderiv ℝ (F∘(u∘f)) z (Z z)=(2:ℕ) • inner ℝ (z-c) (Z z) at b
  rw [flat,two_nsmul] at b
  linarith only [b]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_raising_the_same_conformal_original_mixed_oneform_in_the_true_Euclidean_development_transports_the_unscaled_physical_vector_and_its_radial_orthogonality
