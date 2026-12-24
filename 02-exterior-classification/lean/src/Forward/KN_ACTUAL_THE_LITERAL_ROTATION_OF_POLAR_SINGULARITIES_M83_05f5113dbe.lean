import TOD2_FORWARD_KN_ACTUAL_THE_HALF_EXTERIOR_IN_THE_ORIGINAL_POSITIVE_TRIAD_READS_THE_GENUINE_ANGULAR_HEIGHT_IN_ITS_MASS_DEPENDENT_RAW_ROUND_COORDINATES_M64
import integration_tod3.RecoveryActualDevelopingDifferential
import integration_tod3.SpinActualNativeCayleyLift
import TOD2_FORWARD_KN_ACTUAL_THE_PHYSICAL_STATIONARY_METRIC_MIXED_ROW_ITSELF_IS_THE_EXPLICIT_UNSCALED_CARTESIAN_ROTATION_COVECTOR_ON_THE_WHOLE_ORIGINAL_MASS_SHELL_M80
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford Tod4 PairedGeometry
open scoped Topology Matrix BigOperators ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4900000

theorem kn_actual_a_literal_cartesian_original_rotation_in_the_conformal_metric_has_the_same_complete_radial_rotation_two_form_even_on_its_rotational_axis
    (μ:ℝ) (c y:SpaceModel) (a:Tangent) (nz:knActualOriginalUnscaledRadiusSquared c y≠0):
    let r:= (y-c).ofLp
    let Q:=knActualOriginalUnscaledRadiusSquared c y
    actualRecoveryRotationHalfExterior (knActualOriginalCartesianRotationLowered μ c a) y=
      knActualPhysicalSpinFluxMatrix ((μ^2/Q^2*dot3 a r) • r):=by
  intro r Q
  let π:Ix3→(SpaceModel→L[ℝ]ℝ):=fun i=>PiLp.proj 2 (fun _:Ix3=>ℝ) i
  let R:=knActualOriginalUnscaledRadiusSquared c
  have d(j:Ix3):HasFDerivAt (fun z:SpaceModel=>z j-c j) (π j) y:=(π j).hasFDerivAt.sub_const _
  have dQ:=(((d 0).pow 2).add ((d 1).pow 2)).add ((d 2).pow 2)
  have dj(i:Ix3):fderiv ℝ R y (endUnitAxis i)=2*r i:=by
    rw [show fderiv ℝ R y=_ from dQ.fderiv]
    fin_cases i <;> simp [π,r,endUnitAxis,smul_eq_mul]
  have dq:DifferentiableAt ℝ R y:=dQ.differentiableAt
  let A:=actualNativeCoframeVector (actualSpinCrossMatrix a)
  have Aread(x:SpaceModel):(A x).ofLp=cross3 a x.ofLp:=by
    have rr:=actual_spatial_transfer_vector A x
    rw [show actualSpatialTransferMatrix A=actualSpinCrossMatrix a from actual_native_coframe_vector_writes_matrix _] at rr
    funext i
    rw [show A x i=(actualSpinCrossMatrix a *ᵥ x.ofLp) i from (congrFun rr i).symm]
    fin_cases i <;> simp [actualSpinCrossMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_three,cross3] <;> ring
  have row(x:SpaceModel) (j:Ix3):knActualOriginalCartesianRotationLowered μ c a x j=(μ^2*(R x)⁻¹)*((π j) (A (x-c))):=by
    change μ^2/R x*cross3 a (x-c).ofLp j=(μ^2*(R x)⁻¹)*(A (x-c) j)
    rw [←Aread,div_eq_mul_inv]
  let V:=fun x:SpaceModel=>μ^2*(R x)⁻¹
  have si:=(((hasDerivAt_id (R y)).inv nz).comp_hasFDerivAt y dq.hasFDerivAt).const_mul (μ^2)
  have Vi(i:Ix3):fderiv ℝ V y (endUnitAxis i)= -(μ^2/Q^2)*(2*r i):=by
    rw [show fderiv ℝ V y=_ from si.fderiv]
    simp only [_root_.smul_apply,smul_eq_mul,dj]
    change μ^2*(-1/(Q^2)*(2*r i))=_
    ring
  have deriv(i j:Ix3):normCutSpatialPartial (fun x=>knActualOriginalCartesianRotationLowered μ c a x j) y i=
      -(μ^2/Q^2)*(2*r i)*cross3 a r j+(μ^2/Q)*cross3 a (endUnitAxis i).ofLp j:=by
    let B:SpaceModel→L[ℝ]ℝ:=(π j).comp A
    let b₀:=fun z:SpaceModel=>B (z-c)
    have tr:HasFDerivAt (fun z:SpaceModel=>z-c) (ContinuousLinearMap.id ℝ SpaceModel) y:=(hasFDerivAt_id y).sub_const c
    have b:HasFDerivAt b₀ B y:=by
      have h:=B.hasFDerivAt.comp y tr
      have hm:B.comp (ContinuousLinearMap.id ℝ SpaceModel)=B:=ContinuousLinearMap.comp_id _
      rw [hm] at h
      exact h
    have dV:DifferentiableAt ℝ V y:=si.differentiableAt
    have ds:normCutSpatialPartial V y i= -(μ^2/Q^2)*(2*r i):=Vi i
    have db:normCutSpatialPartial b₀ y i=cross3 a (endUnitAxis i).ofLp j:=by
      change fderiv ℝ b₀ y (endUnitAxis i)=_
      rw [b.fderiv]
      exact congrFun (Aread (endUnitAxis i)) j
    have val:b₀ y=cross3 a r j:=congrFun (Aread (y-c)) j
    have vr:V y=μ^2/Q:=by change μ^2*Q⁻¹=_;rw [div_eq_mul_inv]
    have eq:(fun x=>knActualOriginalCartesianRotationLowered μ c a x j)=(fun x=>V x*b₀ x):=funext (fun x=>row x j)
    rw [eq,SpatialChartCovariance.actual_written_partial_mul V b₀ y i dV b.differentiableAt,ds,db,val,vr]
  have qr:Q=r 0^2+r 1^2+r 2^2:=rfl
  ext i j
  change (1/2:ℝ)*(_-_)=_
  rw [deriv,deriv]
  fin_cases i <;> fin_cases j <;>
    simp [knActualPhysicalSpinFluxMatrix,horizontalCurvatureMatrix,cross3,endUnitAxis,dot3,Pi.smul_apply,smul_eq_mul] <;>
    field_simp [show Q≠0 from nz] <;> rw [qr] <;> ring

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_literal_cartesian_original_rotation_in_the_conformal_metric_has_the_same_complete_radial_rotation_two_form_even_on_its_rotational_axis
