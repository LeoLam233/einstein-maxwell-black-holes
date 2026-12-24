import integration_tod3.SpinActualNativeRiemannReceipt

/-! The native actual metric Hessian gives the curvature symmetries
needed by the original Lichnerowicz current, in any genuine
h-normal coordinates. This works without diagonalizing Ricci. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNativeSpinHessian (h : SpatialCov2) (x : SpaceModel) (i j a b : Ix3) : ℝ :=
  normCutSpatialPartial (fun y=>normCutSpatialPartial (fun z=>h z a b) y j) x i

theorem actual_native_spin_Hessian_commute (h : SpatialCov2) (x : SpaceModel)
    (H : ∀ a b,ContDiffAt ℝ 2 (fun y=>h y a b) x) (i j a b : Ix3) :
    actualNativeSpinHessian h x i j a b=actualNativeSpinHessian h x j i a b :=
  congrArg (fun M : SpinRealMatrix=>M a b) (actual_native_spin_matrix_mixed h x H i j)

theorem actual_native_spin_Hessian_metric_symm (h : SpatialCov2) (x : SpaceModel)
    (S : ∀ᶠ y in 𝓝 x,∀ a b,h y a b=h y b a) (i j a b : Ix3) :
    actualNativeSpinHessian h x i j a b=actualNativeSpinHessian h x i j b a := by
  have E : (fun y=>h y a b)=ᶠ[𝓝 x] fun y=>h y b a := S.mono (fun y hy=>hy a b)
  have Ee : ∀ᶠ y in 𝓝 x,(fun z=>h z a b)=ᶠ[𝓝 y] fun z=>h z b a :=
    eventually_eventually_nhds.2 E
  have D : (fun y=>normCutSpatialPartial (fun z=>h z a b) y j)=ᶠ[𝓝 x]
      fun y=>normCutSpatialPartial (fun z=>h z b a) y j :=
    Ee.mono (fun y hy=>congrArg (fun M : SpaceModel→L[ℝ]ℝ=>M (endUnitAxis j)) hy.fderiv_eq)
  exact congrArg (fun M : SpaceModel→L[ℝ]ℝ=>M (endUnitAxis i)) D.fderiv_eq

theorem actual_native_spin_normal_Gamma_zero (h : SpatialCov2) (x : SpaceModel)
    (normal : ∀ i a b,normCutSpatialPartial (fun y=>h y a b) x i=0) (i : Ix3) :
    actualNativeSpinGamma h i x=0 := by
  ext a b
  simp [actualNativeSpinGamma,norm_original_true_spatial_Christoffel_axes,normal]

theorem actual_native_spin_normal_Gamma_derivative (h : SpatialCov2) (x : SpaceModel)
    (value : h x=1) (normal : ∀ i a b,normCutSpatialPartial (fun y=>h y a b) x i=0)
    (H : ∀ a b,ContDiffAt ℝ 2 (fun y=>h y a b) x)
    (inv : ∀ a b,DifferentiableAt ℝ (fun y=>((h y)⁻¹) a b) x) (i j a b : Ix3) :
    actualNativeSpinPartialMatrix (actualNativeSpinGamma h j) i x b a=
      (actualNativeSpinHessian h x i j a b+actualNativeSpinHessian h x i a j b-
        actualNativeSpinHessian h x i b j a)/2 := by
  change fderiv ℝ (fun y=>normCutIntrinsicGamma h y (endUnitAxis j) (endUnitAxis a) b)
    x (endUnitAxis i)=_
  rw [norm_original_intrinsic_gamma_entry_derivative h x (endUnitAxis i) b j a H inv]
  have Z (l : Ix3) : normCutGammaNum h x j a l=0 := by simp [normCutGammaNum,normal]
  have J : IsUnit (h x).det := by rw [value,Matrix.det_one]; exact isUnit_one
  have inv1 : (h x)⁻¹=(1:SpinRealMatrix) := by
    calc
      _ = (1:SpinRealMatrix)*(h x)⁻¹ := (Matrix.one_mul _).symm
      _ = h x*(h x)⁻¹ := congrArg (fun M : SpinRealMatrix=>M*(h x)⁻¹) value.symm
      _ = _ := Matrix.mul_nonsing_inv _ J
  simp only [Z,mul_zero,zero_add,inv1,Matrix.one_apply,ite_mul,one_mul,zero_mul]
  rw [←Finset.sum_div,Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _)]
  rfl

theorem actual_native_spin_normal_Riemann_Hessian (h : SpatialCov2) (x : SpaceModel)
    (value : h x=1) (normal : ∀ i a b,normCutSpatialPartial (fun y=>h y a b) x i=0)
    (H : ∀ a b,ContDiffAt ℝ 2 (fun y=>h y a b) x)
    (inv : ∀ a b,DifferentiableAt ℝ (fun y=>((h y)⁻¹) a b) x) (i j a b : Ix3) :
    actualNativeSpinMatrixCurvature (actualNativeSpinGamma h) i j x b a=
      (actualNativeSpinHessian h x i a j b-actualNativeSpinHessian h x i b j a-
        actualNativeSpinHessian h x j a i b+actualNativeSpinHessian h x j b i a)/2 := by
  have z (k : Ix3) := actual_native_spin_normal_Gamma_zero h x normal k
  unfold actualNativeSpinMatrixCurvature
  rw [z i,z j,Matrix.zero_mul,sub_self,add_zero,Matrix.sub_apply,
    actual_native_spin_normal_Gamma_derivative h x value normal H inv,
    actual_native_spin_normal_Gamma_derivative h x value normal H inv,
    actual_native_spin_Hessian_commute h x H i j a b]
  ring

theorem actual_native_spin_normal_Riemann_pair_symmetry (h : SpatialCov2) (x : SpaceModel)
    (value : h x=1) (normal : ∀ i a b,normCutSpatialPartial (fun y=>h y a b) x i=0)
    (H : ∀ a b,ContDiffAt ℝ 2 (fun y=>h y a b) x)
    (inv : ∀ a b,DifferentiableAt ℝ (fun y=>((h y)⁻¹) a b) x)
    (S : ∀ᶠ y in 𝓝 x,∀ a b,h y a b=h y b a) (i j a b : Ix3) :
    actualNativeSpinMatrixCurvature (actualNativeSpinGamma h) i j x b a=
      actualNativeSpinMatrixCurvature (actualNativeSpinGamma h) a b x j i := by
  rw [actual_native_spin_normal_Riemann_Hessian h x value normal H inv,
    actual_native_spin_normal_Riemann_Hessian h x value normal H inv]
  have E (i j a b : Ix3) : actualNativeSpinHessian h x i j a b=
      actualNativeSpinHessian h x j i b a :=
    (actual_native_spin_Hessian_commute h x H i j a b).trans
      (actual_native_spin_Hessian_metric_symm h x S j i a b)
  rw [←E i a j b,←E j a i b,←E i b j a,←E j b i a]
  ring

#print axioms actual_native_spin_normal_Gamma_derivative
#print axioms actual_native_spin_normal_Riemann_Hessian
#print axioms actual_native_spin_normal_Riemann_pair_symmetry
end
end EMClassification.Tod3.SpinClifford
