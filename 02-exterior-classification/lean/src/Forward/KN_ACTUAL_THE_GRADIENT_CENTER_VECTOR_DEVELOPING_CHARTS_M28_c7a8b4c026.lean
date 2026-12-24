import integration_tod3.RecoveryActualRotatingScalarRegisteredAcrossOriginalPhysicalAtlas
import integration_tod3.RecoveryActualRoundConeCenter
import integration_tod3.RecoveryActualSameManifoldDevelopsFromLocalImprovedSpin

/-! Genuine chart independence of the cone center Y-DY grad(log l).
Both the scalar and the developing map are read from the same orbit;
the raised logarithmic differential is transported with the actual
inverse metric, not via an independently imposed atlas cocycle. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford PairedGeometry SpatialChartCovariance Tod4
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000
variable {B:Type*} [TopologicalSpace B]

def knActualAtlasPhysicalConeCenter (A:ActualSpatialMetricAtlas B) (l:B→ℝ) (Y:B→SpaceModel) (q x:B):SpaceModel:=
  actualRecoveryConeCenterVector (Y∘(A.chart q).symm) (actualRecoveryLogVector (A.metric q) (l∘(A.chart q).symm)) (A.chart q x)

theorem kn_actual_log_gradient_developed_center_computed_in_any_two_genuine_orbit_charts_is_identical
    (A:ActualSpatialMetricAtlas B) (l:B→ℝ) (Y:B→SpaceModel) (i j x:B)
    (ix:x∈(A.chart i).source) (jx:x∈(A.chart j).source)
    (dl:DifferentiableAt ℝ (l∘(A.chart j).symm) (A.chart j x))
    (dy:DifferentiableAt ℝ (Y∘(A.chart j).symm) (A.chart j x)):
    knActualAtlasPhysicalConeCenter A l Y i x=knActualAtlasPhysicalConeCenter A l Y j x := by
  let e:=A.chart i
  let z:=e x
  let w:=(A.chart j) x
  let T:=A.transition i j
  let J:=actualNativeSpatialJacobian T z
  let v:=l∘(A.chart j).symm
  let F:=Y∘(A.chart j).symm
  have t:T z=w:=A.transition_reads ix
  have c:Tendsto e.symm (𝓝 z) (𝓝 x):=by
    have h:=e.symm.continuousOn.continuousAt (e.open_target.mem_nhds (e.map_source ix))
    change Tendsto e.symm (𝓝 z) (𝓝 (e.symm (e x))) at h
    rwa [e.left_inv ix] at h
  have germ {X:Type} (f:B→X):f∘e.symm=ᶠ[𝓝 z]((f∘(A.chart j).symm)∘T):=
    (c.eventually ((A.chart j).open_source.mem_nhds jx)).mono (fun y hy=>by
      change f (e.symm y)=f ((A.chart j).symm (A.chart j (e.symm y)))
      rw [(A.chart j).left_inv hy])
  have dt:DifferentiableAt ℝ T z:=A.transitionDiff i j x ⟨ix,jx⟩
  have jac:actualChartJacobian T z=J:=by
    ext a b
    change actualChartJacobian T z a b=actualSpatialTransferMatrix (fderiv ℝ T z) a b
    rw [actual_axis_jacobian T z dt,actual_spatial_transfer_axis]
  have di:actualRecoveryLogDifferentialAxis (l∘e.symm) z=J.transpose.mulVec (actualRecoveryLogDifferentialAxis v w):=by
    have h:actualRecoveryLogDifferentialAxis (l∘e.symm) z=actualRecoveryLogDifferentialAxis (v∘T) z:=
      funext fun a=>congrArg (fun L:SpaceModel→L[ℝ]ℝ=>L (endUnitAxis a)) (germ l).fderiv_eq
    rw [h,actual_recovery_scalar_differential_through_same_chart T v z dt (t.symm ▸ dl),t,jac]
  have exact0:(l∘e.symm) z=v w:=by change l (e.symm (e x))=l ((A.chart j).symm (A.chart j x));rw [e.left_inv ix,(A.chart j).left_inv jx]
  have de:nativeSpinConformalLogDifferential (l∘e.symm) z=J.transpose.mulVec (nativeSpinConformalLogDifferential v w):=by
    funext a
    change actualRecoveryLogDifferentialAxis (l∘e.symm) z a/((l∘e.symm) z)=_
    rw [di,exact0]
    change (∑k:Ix3,J k a*actualRecoveryLogDifferentialAxis v w k)/(v w)=
      ∑k:Ix3,J k a*(actualRecoveryLogDifferentialAxis v w k/(v w))
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun k _=>by ring)
  have h:=A.metricTransition i j x ⟨ix,jx⟩
  change A.metric i z=J.transpose*A.metric j (T z)*J at h
  rw [t] at h
  have jU:IsUnit J.det:=by
    have D:=congrArg Matrix.det h
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose] at D
    apply isUnit_iff_ne_zero.mpr
    intro n
    rw [n,zero_mul,mul_zero] at D
    exact (A.metricPositive i z (e.map_source ix)).ne' D
  have uG:=isUnit_iff_ne_zero.mpr (A.metricPositive j w ((A.chart j).map_source jx)).ne'
  let W₁:=actualRecoveryLogVector (A.metric i) (l∘e.symm) z
  let W₂:=actualRecoveryLogVector (A.metric j) v w
  have vec:J.mulVec W₁=W₂:=by
    change J.mulVec (((A.metric i z)⁻¹).mulVec (nativeSpinConformalLogDifferential (l∘e.symm) z))=_
    rw [h,de,actual_recovery_raised_physical_covector_chart _ _ jU uG,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ jU,Matrix.one_mulVec]
    rfl
  have phys:fderiv ℝ T z (WithLp.toLp 2 W₁)=WithLp.toLp 2 W₂:=by
    apply PiLp.ext
    intro a
    exact (congrFun (actual_spatial_transfer_vector (fderiv ℝ T z) (WithLp.toLp 2 W₁)) a).symm.trans (congrFun vec a)
  have deriv:fderiv ℝ (Y∘e.symm) z=(fderiv ℝ F w).comp (fderiv ℝ T z):=by
    rw [(germ Y).fderiv_eq]
    have df:DifferentiableAt ℝ F (T z):=t.symm ▸ dy
    rw [(df.hasFDerivAt.comp z dt.hasFDerivAt).fderiv,t]
  change Y (e.symm (e x))-fderiv ℝ (Y∘e.symm) z (WithLp.toLp 2 W₁)=
    Y ((A.chart j).symm (A.chart j x))-fderiv ℝ F w (WithLp.toLp 2 W₂)
  rw [e.left_inv ix,(A.chart j).left_inv jx,deriv,ContinuousLinearMap.comp_apply,phys]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_log_gradient_developed_center_computed_in_any_two_genuine_orbit_charts_is_identical
