import integration_tod3.RecoveryActualNativeCovectorHessianPull
import integration_tod3.RecoveryActualRotationTwoFormNorm
import integration_tod3.RecoveryActualFlatKillingAffine
import integration_tod3.RecoveryActualDevelopingDifferential

/-! The true rotation two-form of one Killing covector pulls
through the developed Cartesian coordinate by the same Jacobian.
In the actual flat chart the Killing covector is affine, so
its rotation norm is constant rather than merely bounded. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford PairedGeometry SpatialChartCovariance Tod4
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 16500000

def actualRecoveryRotationHalfExterior (p : SpaceModel→Tangent) (x : SpaceModel) : SpinRealMatrix :=
  fun i j=>(1/2:ℝ)*(normCutSpatialPartial (fun y=>p y j) x i-
    normCutSpatialPartial (fun y=>p y i) x j)

theorem actual_recovery_rotation_by_original_covariant_jet
    (g : SpatialCov2) (p : SpaceModel→Tangent) (x : SpaceModel)
    (sy : ∀ᶠ y in 𝓝 x,(g y).transpose=g y) :
    actualRecoveryRotationHalfExterior p x=
      (1/2:ℝ) • (actualRecoveryCovectorJet g p x-(actualRecoveryCovectorJet g p x).transpose) := by
  ext i j
  let D (i j : Ix3) := normCutSpatialPartial (fun y=>p y j) x i
  let G (i j : Ix3) := ∑ k : Ix3,connectionSlots g x i k j*p x k
  change (1/2:ℝ)*(D i j-D j i)=(1/2:ℝ)*((D i j-G i j)-(D j i-G j i))
  have E : G i j=G j i := by
    unfold G
    apply Finset.sum_congr rfl
    intro k _
    rw [actual_spatial_Christoffel_torsion_of_germ g x sy i j k]
  rw [E]
  ring

theorem actual_recovery_rotation_half_exterior_pulls_through_true_chart
    (g : SpatialCov2) (f : SpaceModel→SpaceModel) (p : SpaceModel→Tangent) (x : SpaceModel)
    (hf : ContDiffAt ℝ 2 f x) (hJ : IsUnit (actualChartJacobian f x).det)
    (hG : ∀ᶠ y in 𝓝 (f x),(g y).transpose=g y) (hG0 : IsUnit (g (f x)).det)
    (hGd : ∀ i j,DifferentiableAt ℝ (fun y=>g y i j) (f x))
    (pD : ∀ a,DifferentiableAt ℝ (fun y=>p y a) (f x)) :
    let J := actualChartJacobian f x
    actualRecoveryRotationHalfExterior (actualRecoveryCovectorPull f p) x=
      J.transpose*actualRecoveryRotationHalfExterior p (f x)*J := by
  intro J
  let g' := actualCoordinatePull f g
  have s : ∀ᶠ y in 𝓝 x,(g' y).transpose=g' y := by
    filter_upwards [hf.continuousAt.eventually hG] with y hy
    change ((actualChartJacobian f y).transpose*g (f y)*actualChartJacobian f y).transpose=
      (actualChartJacobian f y).transpose*g (f y)*actualChartJacobian f y
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,hy,mul_assoc]
  rw [actual_recovery_rotation_by_original_covariant_jet g' _ x s,
    actual_recovery_rotation_by_original_covariant_jet g p (f x) hG]
  change (1/2:ℝ) • (actualRecoveryCovectorJet (actualCoordinatePull f g) (actualRecoveryCovectorPull f p) x-
    (actualRecoveryCovectorJet (actualCoordinatePull f g) (actualRecoveryCovectorPull f p) x).transpose)=_
  rw [actual_recovery_covariant_real_one_form_jet_pulls g f p x hf hJ hG hG0 hGd pD]
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_sub,Matrix.sub_mul,mul_assoc,J]

theorem actual_recovery_same_flat_Killing_rotation_form_is_constant
    (U : Set SpaceModel) (O : IsOpen U) (Cn : IsPreconnected U)
    (p : SpaceModel→Tangent) (pS : ∀ a,ContDiffOn ℝ ∞ (fun y=>p y a) U)
    (x : SpaceModel) (hx : x∈U)
    (hK : ∀ y∈U,∀ i j,normCutSpatialPartial (fun z=>p z j) y i+
      normCutSpatialPartial (fun z=>p z i) y j=0) :
    ∃ A : SpinRealMatrix,EqOn (actualRecoveryRotationHalfExterior p) (fun _=>A) U := by
  let V := actualNativeDevelopingVector (fun i y=>p y i)
  have vs : ContDiffOn ℝ ∞ V U := by
    unfold V actualNativeDevelopingVector
    exact ContDiffOn.sum (fun a _=>(pS a).smul_const (endUnitAxis a))
  have dV (y : SpaceModel) (hy : y∈U) (i j : Ix3) :
      actualRecoveryFlatKillingSlot V y i j=normCutSpatialPartial (fun z=>p z j) y i := by
    have D := ((SpatialChartCovariance.axisRead j).hasFDerivAt.comp y
      ((vs.contDiffAt (O.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt).fderiv
    change fderiv ℝ (fun z=>V z j) y=(SpatialChartCovariance.axisRead j).comp (fderiv ℝ V y) at D
    have E : (fun z=>V z j)=(fun z=>p z j) :=
      funext (fun z=>actual_native_developing_vector_component (fun i y=>p y i) z j)
    rw [E] at D
    exact (congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L (endUnitAxis i)) D).symm
  have K (y : SpaceModel) (hy : y∈U) (i j : Ix3) :
      actualRecoveryFlatKillingSlot V y i j+actualRecoveryFlatKillingSlot V y j i=0 := by
    rw [dV y hy i j,dV y hy j i]
    exact hK y hy i j
  obtain ⟨A,c,_,_,a⟩ := actual_recovery_flat_Killing_is_same_affine V U O Cn x hx
    (vs.of_le (by simp)) K
  let B : SpinRealMatrix := fun i j=>(1/2:ℝ)*(A (endUnitAxis i) j-A (endUnitAxis j) i)
  have D (y : SpaceModel) (hy : y∈U) :
      fderiv ℝ V y=A := by
    have E : V=ᶠ[𝓝 y](fun z=>A z+c) := (O.eventually_mem hy).mono fun z hz=>a z hz
    exact E.fderiv_eq.trans (A.hasFDerivAt.add_const c).fderiv
  refine ⟨B,?_⟩
  intro y hy
  ext i j
  change (1/2:ℝ)*(normCutSpatialPartial (fun z=>p z j) y i-
    normCutSpatialPartial (fun z=>p z i) y j)=B i j
  rw [←dV y hy i j,←dV y hy j i]
  unfold actualRecoveryFlatKillingSlot
  rw [D y hy]

#print axioms actual_recovery_rotation_by_original_covariant_jet
#print axioms actual_recovery_rotation_half_exterior_pulls_through_true_chart
#print axioms actual_recovery_same_flat_Killing_rotation_form_is_constant
end
end EMClassification.Tod3.Recovery