import integration_tod3.RecoveryActualSignedAxialMaxwellThroughChart
import integration_tod3.RecoveryActualRotatingBochnerInOriginalChart

/-! True normal jet of the very same raised Killing covector, and
descent of a zero scalar derivative through a genuine invertible
chart. No new vector field is chosen after normalization. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford PairedGeometry SpatialChartCovariance Tod4
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem actual_recovery_same_raised_axial_field_is_differentiable_in_chart
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (p : SpaceModel→Tangent)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω) (Sy : ∀y∈Ω,∀a b,h y a b=h y b a)
    (Po : ∀y∈Ω,∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (x : SpaceModel) (hx : x∈Ω) (pd : ∀i,DifferentiableAt ℝ (fun y=>p y i) x) (j : Ix3) :
    DifferentiableAt ℝ (fun y=>actualNativeRaiseCovector h p y j) x := by
  change DifferentiableAt ℝ (fun y=>∑ k:Ix3,((h y)⁻¹) j k*p y k) x
  exact (HasFDerivAt.fun_sum (u:=(Finset.univ : Finset Ix3)) (fun k _=>
    (((actual_native_spin_inverse_h_smooth Ω h H Sy Po j k).contDiffAt (O.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.mul
       (pd k).hasFDerivAt)).differentiableAt

theorem actual_recovery_same_axial_electric_read_differentiable_in_chart
    (h : SpatialCov2) (p : SpaceModel→Tangent) (u : SpaceModel→ℝ) (x : SpaceModel)
    (U : ContDiffAt ℝ 2 u x) (Xd : ∀i,DifferentiableAt ℝ (fun y=>actualNativeRaiseCovector h p y i) x) :
    DifferentiableAt ℝ (actualRecoveryAxialElectricRead u (actualNativeRaiseCovector h p)) x := by
  let X := actualNativeRaiseCovector h p
  let l := actualRecoveryLogDifferentialAxis u
  have d (i : Ix3) : DifferentiableAt ℝ (fun y=>l y i*X y i) x :=
    (actual_normCutSpatialPartial_of_C2 u x U i).mul (Xd i)
  exact ((d 0).add (d 1)).add (d 2)

theorem actual_recovery_raised_original_covector_jet_in_true_normal_chart
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (p : SpaceModel→Tangent)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω) (Sy : ∀y∈Ω,∀a b,h y a b=h y b a)
    (Po : ∀y∈Ω,∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (x : SpaceModel) (hx : x∈Ω) (h1 : h x=1)
    (hd : ∀ i a b,normCutSpatialPartial (fun y=>h y a b) x i=0)
    (pd : ∀i,DifferentiableAt ℝ (fun y=>p y i) x) (i j : Ix3) :
    normCutSpatialPartial (fun y=>actualNativeRaiseCovector h p y j) x i=actualRecoveryCovectorJet h p x i j := by
  have ki (a b : Ix3) := ((actual_native_spin_inverse_h_smooth Ω h H Sy Po a b).contDiffAt
    (O.mem_nhds hx)).differentiableAt (by simp)
  have inv : (h x)⁻¹=1 := by rw [h1]; simp
  have d (k : Ix3) : normCutSpatialPartial (fun y=>((h y)⁻¹) j k*p y k) x i=
      (1:SpinRealMatrix) j k*normCutSpatialPartial (fun y=>p y k) x i := by
    rw [actual_written_partial_mul (fun y=>((h y)⁻¹) j k) (fun y=>p y k) x i (ki j k) (pd k),
      actual_original_h_inverse_normal_first_jet Ω O h H Sy Po x hx hd i j k,inv,zero_mul,zero_add]
  change normCutSpatialPartial (fun y=>∑ k : Ix3,((h y)⁻¹) j k*p y k) x i=_
  rw [actual_partial_fun_sum (fun k y=>((h y)⁻¹) j k*p y k) x i (fun k=>(ki j k).mul (pd k))]
  simp_rw [d]
  change (1:SpinRealMatrix).mulVec (fun k=>normCutSpatialPartial (fun y=>p y k) x i) j=
    normCutSpatialPartial (fun y=>p y j) x i-∑ k,actualNativeSpinGamma h i x k j*p x k
  rw [Matrix.one_mulVec,actual_native_h_connection_at_normal_jet_zero h x hd i]
  simp

theorem actual_recovery_zero_scalar_differential_descends_through_genuine_chart
    (f : SpaceModel→SpaceModel) (u : SpaceModel→ℝ) (x : SpaceModel)
    (df : DifferentiableAt ℝ f x) (du : DifferentiableAt ℝ u (f x))
    (j : IsUnit (actualChartJacobian f x).det)
    (zero : actualRecoveryLogDifferentialAxis (u∘f) x=0) :
    HasFDerivAt u (0 : SpaceModel→L[ℝ]ℝ) (f x) := by
  let J := actualChartJacobian f x
  have JT : IsUnit J.transpose.det := by rw [Matrix.det_transpose];exact j
  have K := (actual_recovery_scalar_differential_through_same_chart f u x df du).symm.trans zero
  change J.transpose.mulVec (actualRecoveryLogDifferentialAxis u (f x))=0 at K
  have q := congrArg (fun v:Tangent=>J.transpose⁻¹.mulVec v) K
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ JT,Matrix.one_mulVec,Matrix.mulVec_zero] at q
  have d : fderiv ℝ u (f x)=0 := by
    apply ContinuousLinearMap.ext
    intro v
    have a (i : Ix3) : fderiv ℝ u (f x) (endUnitAxis i)=0 := congrFun q i
    have z := congrArg (fderiv ℝ u (f x)) (sum_smul_endUnitAxis v)
    rw [map_sum] at z
    simp only [map_smul,a,smul_zero,Finset.sum_const_zero] at z
    exact z.symm
  rw [←d]
  exact du.hasFDerivAt

#print axioms actual_recovery_same_axial_electric_read_differentiable_in_chart
#print axioms actual_recovery_raised_original_covector_jet_in_true_normal_chart
#print axioms actual_recovery_zero_scalar_differential_descends_through_genuine_chart
end
end EMClassification.Tod3.Recovery
