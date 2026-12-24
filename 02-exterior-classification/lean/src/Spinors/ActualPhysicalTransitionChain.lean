import integration_tod3.SpinActualSpatialVolumeAtlas
import integration_tod3.SpinActualQuaternionRelativeSign

/-! The actual physical chart derivatives satisfy the cocycle relation.
Therefore on real overlaps the product of two Quaternion lifts differs
from the third lift by exactly the Z/2 sign used for the spin obstruction.
No independent SO(3) cocycle is assumed for the metric. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem actual_spatial_transfer_comp
    (A B : SpaceModel→L[ℝ]SpaceModel) :
    actualSpatialTransferMatrix (A.comp B)=actualSpatialTransferMatrix A*actualSpatialTransferMatrix B := by
  ext i j
  rw [actual_spatial_transfer_axis,Matrix.mul_apply]
  change A (B (endUnitAxis j)) i=
    ∑ k : Ix3,actualSpatialTransferMatrix A i k*actualSpatialTransferMatrix B k j
  have H := congrFun (actual_spatial_transfer_vector A (B (endUnitAxis j))) i
  simpa only [Matrix.mulVec,dotProduct,actual_spatial_transfer_axis] using H.symm

variable {M : Type*} [TopologicalSpace M]

theorem ActualSpatialMetricAtlas.transition_derivative_actual_triple
    (A : ActualSpatialMetricAtlas M) {p q r x : M}
    (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source) (hr : x∈(A.chart r).source) :
    actualSpatialTransferMatrix (fderiv ℝ (A.transition p r) (A.chart p x))=
      actualSpatialTransferMatrix (fderiv ℝ (A.transition q r) (A.chart q x))*
      actualSpatialTransferMatrix (fderiv ℝ (A.transition p q) (A.chart p x)) := by
  let a := A.chart p
  let b := A.chart q
  let c := A.chart r
  let F := A.transition p q
  let G := A.transition q r
  let K := A.transition p r
  let U := a.target∩a.symm ⁻¹' b.source
  have Uo : IsOpen U := a.symm.continuousOn.isOpen_inter_preimage a.open_target b.open_source
  have xU : a x∈U := by
    refine ⟨a.map_source hp,?_⟩
    change a.symm (a x)∈b.source
    rwa [a.left_inv hp]
  have E : (G ∘ F)=ᶠ[𝓝 (a x)] K := (Uo.eventually_mem xU).mono (fun y hy=>by
    change c (b.symm (b (a.symm y)))=c (a.symm y)
    rw [b.left_inv hy.2])
  have D₁ : DifferentiableAt ℝ F (a x) := A.transitionDiff p q x ⟨hp,hq⟩
  have Q : F (a x)=b x := A.transition_reads hp
  have D₂ : DifferentiableAt ℝ G (F (a x)) := by
    rw [Q]
    exact A.transitionDiff q r x ⟨hq,hr⟩
  have D₃ : fderiv ℝ (G ∘ F) (a x)=(fderiv ℝ G (F (a x))).comp (fderiv ℝ F (a x)) :=
    (D₂.hasFDerivAt.comp (a x) D₁.hasFDerivAt).fderiv
  change actualSpatialTransferMatrix (fderiv ℝ K (a x))=
    actualSpatialTransferMatrix (fderiv ℝ G (b x))*actualSpatialTransferMatrix (fderiv ℝ F (a x))
  rw [←E.fderiv_eq,D₃,Q,actual_spatial_transfer_comp]

theorem ActualSpatialMetricAtlas.physical_spin_lift_defect_is_only_relative_sign
    (A : ActualSpatialMetricAtlas M) {p q r x : M}
    (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source) (hr : x∈(A.chart r).source)
    (P Q R : SpinRealMatrix) (up : IsUnit P.det)
    (s t u : NativeSpinQuaternion)
    (hs : nativeSpinQNorm s=1) (ht : nativeSpinQNorm t=1) (hu : nativeSpinQNorm u=1)
    (PQ : Q*actualSpatialTransferMatrix (fderiv ℝ (A.transition p q) (A.chart p x))=nativeSpinQMatrix s*P)
    (QR : R*actualSpatialTransferMatrix (fderiv ℝ (A.transition q r) (A.chart q x))=nativeSpinQMatrix t*Q)
    (PR : R*actualSpatialTransferMatrix (fderiv ℝ (A.transition p r) (A.chart p x))=nativeSpinQMatrix u*P) :
    let k := nativeSpinQProduct t s
    nativeSpinQNorm k=1 ∧ nativeSpinQMatrix k=nativeSpinQMatrix u ∧
      (if actualNativeRelativeSpinSign k u=0 then u else -u)=k := by
  let k := nativeSpinQProduct t s
  have norm : nativeSpinQNorm k=1 := by
    unfold k
    rw [actual_spin_quaternion_norm_product,ht,hs,one_mul]
  have X : nativeSpinQMatrix k*P=nativeSpinQMatrix u*P := by
    unfold k
    rw [actual_spin_quaternion_real_rotation_composes,Matrix.mul_assoc,←PQ,←Matrix.mul_assoc,←QR,
      Matrix.mul_assoc,←A.transition_derivative_actual_triple hp hq hr,PR]
  have E : nativeSpinQMatrix k=nativeSpinQMatrix u := by
    have O := congrArg (fun B : SpinRealMatrix=>B*P⁻¹) X
    simpa only [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ up,Matrix.mul_one] using O
  exact ⟨norm,E,(actual_native_relative_spin_sign_reads k u norm hu E).2⟩

#print axioms actual_spatial_transfer_comp
#print axioms ActualSpatialMetricAtlas.transition_derivative_actual_triple
#print axioms ActualSpatialMetricAtlas.physical_spin_lift_defect_is_only_relative_sign
end
end EMClassification.Tod3.SpinClifford
