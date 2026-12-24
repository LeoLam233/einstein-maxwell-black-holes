import integration_tod3.SpinActualSpatialVolumeOverlap
import Mathlib.Tactic.NoncommRing

/-! The exact three-dimensional metric connection in arbitrary
written charts. Comparison retains the physical spatial Jacobian
and its real Hessian; both are computed from the chart transition. -/
namespace EMClassification.Tod3.SpinClifford
open Filter Set
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000

def actualNativeSpatialJacobian (f : SpaceModel→SpaceModel) (x : SpaceModel) : SpinRealMatrix :=
  actualSpatialTransferMatrix (fderiv ℝ f x)

theorem actual_native_spatial_Jacobian_slot
    (f : SpaceModel→SpaceModel) (x : SpaceModel) (D : DifferentiableAt ℝ f x) (a i : Ix3) :
    actualNativeSpatialJacobian f x a i=normCutSpatialPartial (fun y=>f y a) x i := by
  let P : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) a
  have K := P.hasFDerivAt.comp x D.hasFDerivAt
  change HasFDerivAt (fun y=>f y a) (P.comp (fderiv ℝ f x)) x at K
  rw [actualNativeSpatialJacobian,actual_spatial_transfer_axis,normCutSpatialPartial,K.fderiv]
  rfl

theorem actual_native_spatial_axis_partial_comp
    (f : SpaceModel→SpaceModel) (q : SpaceModel→ℝ) (x : SpaceModel) (i : Ix3)
    (hf : DifferentiableAt ℝ f x) (hq : DifferentiableAt ℝ q (f x)) :
    normCutSpatialPartial (q ∘ f) x i=
      ∑ a,actualNativeSpatialJacobian f x a i*normCutSpatialPartial q (f x) a := by
  unfold normCutSpatialPartial
  rw [(hq.hasFDerivAt.comp x hf.hasFDerivAt).fderiv]
  change (fderiv ℝ q (f x)) (fderiv ℝ f x (endUnitAxis i))=_
  rw [←sum_smul_endUnitAxis (fderiv ℝ f x (endUnitAxis i))]
  simp only [map_sum,map_smul,smul_eq_mul,actualNativeSpatialJacobian,actual_spatial_transfer_axis]

theorem actual_native_spatial_matrix_partial_comp
    (f : SpaceModel→SpaceModel) (Q : SpaceModel→SpinRealMatrix) (x : SpaceModel) (i : Ix3)
    (hf : DifferentiableAt ℝ f x) (hq : ∀ a b,DifferentiableAt ℝ (fun y=>Q y a b) (f x)) :
    actualNativeSpinPartialMatrix (Q ∘ f) i x=
      ∑ a,actualNativeSpatialJacobian f x a i • actualNativeSpinPartialMatrix Q a (f x) := by
  ext a b
  simp only [actualNativeSpinPartialMatrix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact actual_native_spatial_axis_partial_comp f (fun y=>Q y a b) x i hf (hq a b)

theorem actual_native_spatial_axis_partial_C2 (q : SpaceModel→ℝ) (x : SpaceModel)
    (h : ContDiffAt ℝ 2 q x) (a : Ix3) :
    HasFDerivAt (fun y=>normCutSpatialPartial q y a)
      ((ContinuousLinearMap.apply ℝ ℝ (endUnitAxis a)).comp (fderiv ℝ (fderiv ℝ q) x)) x := by
  have D := (h.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero
  exact (ContinuousLinearMap.apply ℝ ℝ (endUnitAxis a)).hasFDerivAt.comp x D.hasFDerivAt

theorem actual_native_spatial_axes_Hessian_symmetric (q : SpaceModel→ℝ) (x : SpaceModel)
    (h : ContDiffAt ℝ 2 q x) (a b : Ix3) :
    normCutSpatialPartial (fun y=>normCutSpatialPartial q y b) x a=
      normCutSpatialPartial (fun y=>normCutSpatialPartial q y a) x b := by
  change fderiv ℝ (fun y=>normCutSpatialPartial q y b) x (endUnitAxis a)=
    fderiv ℝ (fun y=>normCutSpatialPartial q y a) x (endUnitAxis b)
  rw [(actual_native_spatial_axis_partial_C2 q x h b).fderiv,
    (actual_native_spatial_axis_partial_C2 q x h a).fderiv]
  exact (h.isSymmSndFDerivAt (by simp)) _ _

theorem actual_native_spatial_jacobian_has_real_Hessian
    (f : SpaceModel→SpaceModel) (x : SpaceModel) (C : ContDiffAt ℝ 2 f x) :
    (∀ a b,DifferentiableAt ℝ (fun y=>actualNativeSpatialJacobian f y a b) x) ∧
      ∀ a b c,actualNativeSpinPartialMatrix (actualNativeSpatialJacobian f) b x a c=
        actualNativeSpinPartialMatrix (actualNativeSpatialJacobian f) c x a b := by
  have n : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ f y := by
    have H : ∀ᶠ y in 𝓝 x,ContDiffAt ℝ 2 f y := C.eventually (by decide)
    exact H.mono (fun y hy=>hy.differentiableAt (by decide))
  have d (a : Ix3) : ContDiffAt ℝ 2 (fun y=>f y a) x := by
    let P : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) a
    change ContDiffAt ℝ 2 (P ∘ f) x
    exact P.contDiff.contDiffAt.comp x C
  have E (a b : Ix3) : (fun y=>actualNativeSpatialJacobian f y a b)=ᶠ[𝓝 x]
      (fun y=>normCutSpatialPartial (fun w=>f w a) y b) :=
    n.mono (fun y hy=>actual_native_spatial_Jacobian_slot f y hy a b)
  constructor
  · intro a b
    exact (actual_native_spatial_axis_partial_C2 _ x (d a) b).differentiableAt.congr_of_eventuallyEq (E a b)
  · intro a b c
    have h (i j : Ix3) :
        actualNativeSpinPartialMatrix (actualNativeSpatialJacobian f) i x a j=
          normCutSpatialPartial (fun y=>normCutSpatialPartial (fun w=>f w a) y j) x i :=
      congrArg (fun D : SpaceModel→L[ℝ]ℝ=>D (endUnitAxis i)) (E a j).fderiv_eq
    rw [h,h,actual_native_spatial_axes_Hessian_symmetric _ x (d a)]

def actualSpatialConnectionTorsionFree (C : Ix3→SpinRealMatrix) : Prop :=
  ∀ i j k,C i k j=C j k i

theorem actual_native_spatial_Gamma_torsion (h : SpatialCov2) (x : SpaceModel)
    (hs : ∀ᶠ y in 𝓝 x,(h y).transpose=h y) :
    actualSpatialConnectionTorsionFree (fun i=>actualNativeSpinGamma h i x) := by
  intro i j k
  have d (a b l : Ix3) : normCutSpatialPartial (fun y=>h y a b) x l=
      normCutSpatialPartial (fun y=>h y b a) x l := by
    have E : (fun y=>h y a b)=ᶠ[𝓝 x] (fun y=>h y b a) :=
      hs.mono (fun y hy=>congrArg (fun M : SpinRealMatrix=>M b a) hy)
    exact congrArg (fun D : SpaceModel→L[ℝ]ℝ=>D (endUnitAxis l)) E.fderiv_eq
  change normCutIntrinsicGamma h x (endUnitAxis i) (endUnitAxis j) k=
    normCutIntrinsicGamma h x (endUnitAxis j) (endUnitAxis i) k
  simp only [norm_original_true_spatial_Christoffel_axes]
  apply Finset.sum_congr rfl
  intro l _
  rw [d i j l]
  ring

theorem actual_native_spatial_metric_connection_unique
    (h : SpatialCov2) (x : SpaceModel) (C : Ix3→SpinRealMatrix)
    (hd : IsUnit (h x).det) (hs : ∀ᶠ y in 𝓝 x,(h y).transpose=h y)
    (t : actualSpatialConnectionTorsionFree C)
    (c : ∀ i,actualNativeSpinMetricPartial h i x=(C i).transpose*h x+h x*C i) :
    ∀ i,C i=actualNativeSpinGamma h i x := by
  let D := fun i=>actualNativeSpinGamma h i x
  have s (i j : Ix3) : h x i j=h x j i :=
    congrArg (fun M : SpinRealMatrix=>M j i) hs.self_of_nhds
  have L (B : Ix3→SpinRealMatrix) (T : actualSpatialConnectionTorsionFree B)
      (H : ∀ i,actualNativeSpinMetricPartial h i x=(B i).transpose*h x+h x*B i)
      (i j k : Ix3) :
      (actualNativeSpinMetricPartial h i x k j+actualNativeSpinMetricPartial h j x k i-
        actualNativeSpinMetricPartial h k x i j)=2*(h x*B i) k j := by
    rw [H i,H j,H k]
    simp only [Matrix.add_apply,Matrix.transpose_apply,Matrix.mul_apply,Finset.mul_sum,
      ←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [T i k a,T j k a,T j i a,s a i]
    ring
  intro i
  have N : h x*C i=h x*D i := by
    ext k j
    have A := L C t c i j k
    have B := L D (actual_native_spatial_Gamma_torsion h x hs)
      (fun l=>actual_native_spin_metric_compatible h l x hd hs) i j k
    linarith only [A,B]
  have X := congrArg (fun Q : SpinRealMatrix=>(h x)⁻¹*Q) N
  simpa only [←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hd,Matrix.one_mul] using X

#print axioms actual_native_spatial_axis_partial_comp
#print axioms actual_native_spatial_matrix_partial_comp
#print axioms actual_native_spatial_jacobian_has_real_Hessian
#print axioms actual_native_spatial_Gamma_torsion
#print axioms actual_native_spatial_metric_connection_unique
end
end EMClassification.Tod3.SpinClifford