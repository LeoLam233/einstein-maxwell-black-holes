import TOD2_FORWARD_KN_ACTUAL_VANISHING_ORIGINAL_COVARIANT_HESSIAN_GIVES_THE_PARALLEL_RAISED_ELECTRIC_FIELD_IN_ALL_TRUE_COORDINATE_SLOTS_M30
import integration_tod3.RecoveryActualRotatingScalarRegisteredAcrossOriginalPhysicalAtlas
import integration_tod3.RecoveryActualFlatKillingAffine

/-! Calibrate the center-producing Wu on the distinguished end rather
than stipulate a unit vector at every orbit point. The smooth scalar
u itself defines a genuine covector in all charts; its norm is a
single scalar on the original connected space and its derivative is
twice the physical Hessian contraction. -/
namespace EMClassification.Tod3.Recovery
open Set Function Filter SpinClifford PairedGeometry SpatialChartCovariance Tod4
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
variable {B:Type*} [TopologicalSpace B]

def knActualGenuineOrbitScalarCovector (A:ActualSpatialMetricAtlas B) (u:B→ℝ) (q:B):SpaceModel→Tangent:=
  actualRecoveryLogDifferentialAxis (u∘(A.chart q).symm)

theorem kn_actual_differential_of_one_genuine_orbit_scalar_is_a_covector_in_every_native_chart
    (A:ActualSpatialMetricAtlas B) (u:B→ℝ)
    (U:∀q,ContDiffOn ℝ ∞ (u∘(A.chart q).symm) (A.chart q).target):
    ActualRecoveryGenuineSpatialCovector A (knActualGenuineOrbitScalarCovector A u) := by
  intro i j x hx
  obtain ⟨ix,jx⟩:=hx
  let e:=A.chart i
  let z:=e x
  let w:=(A.chart j) x
  let T:=A.transition i j
  let J:=actualNativeSpatialJacobian T z
  let v:=u∘(A.chart j).symm
  have du:DifferentiableAt ℝ v w:=((U j).contDiffAt ((A.chart j).open_target.mem_nhds ((A.chart j).map_source jx))).differentiableAt (by simp)
  have t:T z=w:=A.transition_reads ix
  have c:Tendsto e.symm (𝓝 z) (𝓝 x):=by
    have h:=e.symm.continuousOn.continuousAt (e.open_target.mem_nhds (e.map_source ix))
    change Tendsto e.symm (𝓝 z) (𝓝 (e.symm (e x))) at h
    rwa [e.left_inv ix] at h
  have germ:u∘e.symm=ᶠ[𝓝 z](v∘T):=(c.eventually ((A.chart j).open_source.mem_nhds jx)).mono (fun y hy=>by
    change u (e.symm y)=u ((A.chart j).symm (A.chart j (e.symm y)))
    rw [(A.chart j).left_inv hy])
  have dt:DifferentiableAt ℝ T z:=A.transitionDiff i j x ⟨ix,jx⟩
  have jac:actualChartJacobian T z=J:=by
    ext a b
    change actualChartJacobian T z a b=actualSpatialTransferMatrix (fderiv ℝ T z) a b
    rw [actual_axis_jacobian T z dt,actual_spatial_transfer_axis]
  have g:actualRecoveryLogDifferentialAxis (u∘e.symm) z=actualRecoveryLogDifferentialAxis (v∘T) z:=
    funext fun a=>congrArg (fun L:SpaceModel→L[ℝ]ℝ=>L (endUnitAxis a)) germ.fderiv_eq
  change actualRecoveryLogDifferentialAxis (u∘e.symm) z=J.transpose.mulVec (actualRecoveryLogDifferentialAxis v w)
  rw [g,actual_recovery_scalar_differential_through_same_chart T v z dt (t.symm ▸ du),t,jac]

theorem kn_actual_norm_of_the_registered_electric_gradient_is_its_original_intrinsic_energy
    (h:SpatialCov2) (u:SpaceModel→ℝ) (x:SpaceModel):
    actualRecoveryAxialElectricRead u (actualNativeRaiseCovector h (actualRecoveryLogDifferentialAxis u)) x=
      actualRecoveryElectricNormSquared h u x := by
  simp only [actualRecoveryAxialElectricRead,dot3,actualNativeRaiseCovector,actualRecoveryElectricNormSquared,
    Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  ring

theorem kn_actual_entire_connected_orbit_has_unit_norm_and_parallel_true_gradient_from_the_one_end_electric_normalization
    [PreconnectedSpace B] (A:ActualSpatialMetricAtlas B) (u:B→ℝ)
    (U:∀q,ContDiffOn ℝ ∞ (u∘(A.chart q).symm) (A.chart q).target)
    (sy:∀q z,z∈(A.chart q).target→∀i j,A.metric q z i j=A.metric q z j i)
    (po:∀q z,z∈(A.chart q).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric q z) v)
    (zero:∀q z,z∈(A.chart q).target→actualRecoveryCovariantHessian (A.metric q) (u∘(A.chart q).symm) z=0)
    (escape:ℕ→B)
    (outer:Tendsto (fun n=>actualRecoveryElectricNormSquared (A.metric (escape n))
      (u∘(A.chart (escape n)).symm) (A.chart (escape n) (escape n))) atTop (𝓝 1)):
    ∀q z,z∈(A.chart q).target→
      (∑j:Ix3,normCutSpatialPartial (u∘(A.chart q).symm) z j*
        actualRecoveryGradient (A.metric q) (u∘(A.chart q).symm) z j)=1 ∧
      ∀i k,actualRecoveryWrittenCovariant (A.metric q) (actualRecoveryGradient (A.metric q) (u∘(A.chart q).symm)) z i k=0 := by
  let p:=knActualGenuineOrbitScalarCovector A u
  let f:=actualRecoveryAtlasAxialScalar A u p
  have cov:=kn_actual_differential_of_one_genuine_orbit_scalar_is_a_covector_in_every_native_chart A u U
  have germ (q:B) (z:SpaceModel) (hz:z∈(A.chart q).target):
      f∘(A.chart q).symm=ᶠ[𝓝 z]actualRecoveryElectricNormSquared (A.metric q) (u∘(A.chart q).symm):=by
    have target:z∈A.halfWrittenTarget univ q:=⟨hz,mem_univ _⟩
    have G:=actual_recovery_registered_axial_scalar_has_true_germ_on_original_half A univ isOpen_univ u p cov
      (fun i y hy=>((U i).contDiffAt ((A.chart i).open_target.mem_nhds hy.1)).differentiableAt (by simp)) q z target
    exact G.mono (fun y hy=>hy.trans (kn_actual_norm_of_the_registered_electric_gradient_is_its_original_intrinsic_energy _ _ y))
  have fd (q:B) (x:SpaceModel) (hx:x∈A.halfWrittenTarget univ q):
      HasFDerivAt (f∘(A.chart q).symm) (0:SpaceModel→L[ℝ]ℝ) x:=by
    let h:=A.metric q
    let v:=u∘(A.chart q).symm
    let Ω:=(A.chart q).target
    have O:= (A.chart q).open_target
    have deriv:DifferentiableAt ℝ (actualRecoveryElectricNormSquared h v) x:=by
      have K (a b:Ix3):DifferentiableAt ℝ (fun y=>(h y)⁻¹ a b) x:=
        ((actual_native_spin_inverse_h_smooth Ω h (A.metricSmooth q) (sy q) (po q) a b).contDiffAt (O.mem_nhds hx.1)).differentiableAt (by simp)
      have D (a:Ix3):DifferentiableAt ℝ (fun y=>actualRecoveryLogDifferentialAxis v y a) x:=
        ((actual_normCutSpatialPartial_smoothCoefficients v Ω O (U q) a).contDiffAt (O.mem_nhds hx.1)).differentiableAt (by simp)
      exact DifferentiableAt.fun_sum (fun a (_:a∈Finset.univ)=>DifferentiableAt.fun_sum (fun b (_:b∈Finset.univ)=>(K a b).mul ((D a).mul (D b))))
    have j (i:Ix3):normCutSpatialPartial (actualRecoveryElectricNormSquared h v) x i=0:=by
      rw [actual_recovery_same_electric_norm_derivative_is_Hessian_contraction Ω O h v (A.metricSmooth q) (U q) (sy q) (po q) x hx.1 i]
      simp [actualRecoveryHessianElectricContraction,show actualRecoveryCovariantHessian h v x=0 from zero q x hx.1]
    have j0:=actual_recovery_linear_map_zero_on_three_axes (fderiv ℝ (actualRecoveryElectricNormSquared h v) x) j
    rw [←j0]
    exact deriv.hasFDerivAt.congr_of_eventuallyEq (germ q x hx.1)
  have cn:=actual_written_zero_derivative_is_one_constant_on_connected_original_side A univ isOpen_univ isPreconnected_univ f fd
  have af (n:ℕ):f (escape n)=actualRecoveryElectricNormSquared (A.metric (escape n))
      (u∘(A.chart (escape n)).symm) (A.chart (escape n) (escape n)):=
    kn_actual_norm_of_the_registered_electric_gradient_is_its_original_intrinsic_energy _ _ _
  intro q z hz
  have localRead: f ((A.chart q).symm z)=actualRecoveryElectricNormSquared (A.metric q) (u∘(A.chart q).symm) z:=(germ q z hz).self_of_nhds
  have eq:(fun n=>actualRecoveryElectricNormSquared (A.metric (escape n)) (u∘(A.chart (escape n)).symm) (A.chart (escape n) (escape n)))=
      fun _ : ℕ=>f ((A.chart q).symm z):=funext (fun n=>(af n).symm.trans (cn _ (mem_univ _) _ (mem_univ _)))
  rw [eq] at outer
  have one:f ((A.chart q).symm z)=1:=tendsto_nhds_unique tendsto_const_nhds outer
  refine ⟨?_,kn_actual_vanishing_same_written_Hessian_makes_the_genuine_electric_gradient_parallel (A.chart q).target (A.chart q).open_target (A.metric q) _ (A.metricSmooth q) (U q) (sy q) (po q) z hz (zero q z hz)⟩
  have v:=(kn_actual_norm_of_the_registered_electric_gradient_is_its_original_intrinsic_energy _ _ _).trans (localRead.symm.trans one)
  simp only [Fin.sum_univ_three]
  exact v

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_entire_connected_orbit_has_unit_norm_and_parallel_true_gradient_from_the_one_end_electric_normalization
