import integration_tod3.RecoveryActualSignedAxialMaxwellThroughChart
import integration_tod3.SpinActualSpatialVolumeAtlas
import integration_tod3.RecoveryActualGloballyFixedEqualityBranch

/-! The rotating Xu is ONE physical scalar on the original atlas. Read
it in the chart centered at each point; genuine covector transitions of
the original shift, the physical metric and the scalar u prove all other
chart readings, including along a spatially varying choice of chart. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford PairedGeometry SpatialChartCovariance Tod4
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000

variable {B : Type*} [TopologicalSpace B]

def actualRecoveryAtlasAxialScalar (A : ActualSpatialMetricAtlas B) (u : B→ℝ)
    (p : B→SpaceModel→Tangent) (x : B) : ℝ :=
  actualRecoveryAxialElectricRead (u∘(A.chart x).symm) (actualNativeRaiseCovector (A.metric x) (p x)) (A.chart x x)

def ActualRecoveryGenuineSpatialCovector (A : ActualSpatialMetricAtlas B)
    (p : B→SpaceModel→Tangent) : Prop :=
  ∀ i j x,x∈(A.chart i).source∩(A.chart j).source→
    p i (A.chart i x)=(actualNativeSpatialJacobian (A.transition i j) (A.chart i x)).transpose.mulVec (p j (A.chart j x))

theorem actual_recovery_original_axial_scalar_same_in_each_physical_chart
    (A : ActualSpatialMetricAtlas B) (u : B→ℝ) (p : B→SpaceModel→Tangent)
    (pc : ActualRecoveryGenuineSpatialCovector A p) (i j x : B)
    (ix : x∈(A.chart i).source) (jx : x∈(A.chart j).source)
    (du : DifferentiableAt ℝ (u∘(A.chart j).symm) (A.chart j x)) :
    actualRecoveryAxialElectricRead (u∘(A.chart i).symm) (actualNativeRaiseCovector (A.metric i) (p i)) (A.chart i x)=
      actualRecoveryAxialElectricRead (u∘(A.chart j).symm) (actualNativeRaiseCovector (A.metric j) (p j)) (A.chart j x) := by
  let e := A.chart i
  let z := e x
  let w := (A.chart j) x
  let T := A.transition i j
  let J := actualNativeSpatialJacobian T z
  let v := u∘(A.chart j).symm
  have t : T z=w := A.transition_reads ix
  have c : Tendsto e.symm (𝓝 z) (𝓝 x) := by
    have h := e.symm.continuousOn.continuousAt (e.open_target.mem_nhds (e.map_source ix))
    change Tendsto e.symm (𝓝 z) (𝓝 (e.symm (e x))) at h
    rwa [e.left_inv ix] at h
  have germ : u∘e.symm=ᶠ[𝓝 z](v∘T) := (c.eventually ((A.chart j).open_source.mem_nhds jx)).mono (fun y hy=>by
    change u (e.symm y)=u ((A.chart j).symm (A.chart j (e.symm y)))
    rw [(A.chart j).left_inv hy])
  have dt : DifferentiableAt ℝ T z := A.transitionDiff i j x ⟨ix,jx⟩
  have jac : actualChartJacobian T z=J := by
    ext a b
    change actualChartJacobian T z a b=actualSpatialTransferMatrix (fderiv ℝ T z) a b
    rw [actual_axis_jacobian T z dt,actual_spatial_transfer_axis]
  have di : actualRecoveryLogDifferentialAxis (u∘e.symm) z=J.transpose.mulVec (actualRecoveryLogDifferentialAxis v w) := by
    have d : actualRecoveryLogDifferentialAxis (u∘e.symm) z=actualRecoveryLogDifferentialAxis (v∘T) z :=
      funext fun a=>congrArg (fun L:SpaceModel→L[ℝ]ℝ=>L (endUnitAxis a)) germ.fderiv_eq
    rw [d,actual_recovery_scalar_differential_through_same_chart T v z dt (t.symm ▸ du),t,jac]
  have h := A.metricTransition i j x ⟨ix,jx⟩
  change A.metric i z=J.transpose*A.metric j (T z)*J at h
  rw [t] at h
  have jU : IsUnit J.det := by
    have D := congrArg Matrix.det h
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose] at D
    apply isUnit_iff_ne_zero.mpr
    intro n
    rw [n,zero_mul,mul_zero] at D
    exact (A.metricPositive i z (e.map_source ix)).ne' D
  have uG := isUnit_iff_ne_zero.mpr (A.metricPositive j w ((A.chart j).map_source jx)).ne'
  have r := pc i j x ⟨ix,jx⟩
  change p i z=J.transpose.mulVec (p j w) at r
  have X : actualNativeRaiseCovector (A.metric i) (p i) z=J⁻¹.mulVec (actualNativeRaiseCovector (A.metric j) (p j) w) := by
    unfold actualNativeRaiseCovector
    rw [h,r,actual_recovery_raised_physical_covector_chart _ _ jU uG]
  have pair (a b:Tangent) : dot3 (J.transpose.mulVec a) b=dot3 a (J.mulVec b) := by
    simp only [dot3,Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.transpose_apply]
    ring
  change dot3 (actualRecoveryLogDifferentialAxis (u∘e.symm) z) (actualNativeRaiseCovector (A.metric i) (p i) z)=_
  rw [di,X,pair,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ jU,Matrix.one_mulVec]
  rfl

theorem actual_recovery_registered_axial_scalar_has_true_germ_on_original_half
    (A : ActualSpatialMetricAtlas B) (W : Set B) (Wo : IsOpen W) (u : B→ℝ) (p : B→SpaceModel→Tangent)
    (pc : ActualRecoveryGenuineSpatialCovector A p)
    (d : ∀ i y,y∈A.halfWrittenTarget W i→DifferentiableAt ℝ (u∘(A.chart i).symm) y)
    (i : B) (y : SpaceModel) (hy : y∈A.halfWrittenTarget W i) :
    actualRecoveryAtlasAxialScalar A u p ∘ (A.chart i).symm=ᶠ[𝓝 y]
      actualRecoveryAxialElectricRead (u∘(A.chart i).symm) (actualNativeRaiseCovector (A.metric i) (p i)) := by
  filter_upwards [(A.halfWrittenTarget_open W Wo i).eventually_mem hy] with z hz
  let x := (A.chart i).symm z
  have hx : x∈(A.chart i).source := (A.chart i).map_target hz.1
  have e : (A.chart i) x=z := (A.chart i).right_inv hz.1
  have h := actual_recovery_original_axial_scalar_same_in_each_physical_chart A u p pc x i x (A.memSource x) hx
    (e.symm ▸ d i z hz)
  change actualRecoveryAtlasAxialScalar A u p x=_
  rw [e] at h
  exact h

#print axioms actual_recovery_original_axial_scalar_same_in_each_physical_chart
#print axioms actual_recovery_registered_axial_scalar_has_true_germ_on_original_half
end
end EMClassification.Tod3.Recovery
