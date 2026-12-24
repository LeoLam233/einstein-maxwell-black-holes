import integration_tod3.SpinActualNativeNormalCurvatureSymmetry
import integration_tod3.SpinActualNativeRiemannReceipt
import TOD4_HORIZONTAL_ACTUAL_GAUSS_DERIVATIVE_TRACE_R3

/-! The six genuine scalar-curvature slots of the original spatial
metric, in an orthonormal normal coordinate frame.  The three
ordered 2-planes agree with the Clifford rotation convention. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter
open scoped Topology ContDiff BigOperators
noncomputable section

def actualSpinPlane (i : Fin 3) : Ix3×Ix3 := ![(0,1),(0,2),(1,2)] i

def actualNativePlaneCurv (h : SpatialCov2) (x : SpaceModel) (p q : Fin 3) : ℝ :=
  actualNativeSpinMatrixCurvature (actualNativeSpinGamma h)
    (actualSpinPlane p).1 (actualSpinPlane p).2 x (actualSpinPlane q).2 (actualSpinPlane q).1

theorem actual_native_normal_plane_curv_pair_symmetry
    (h : SpatialCov2) (x : SpaceModel) (value : h x=1)
    (normal : ∀ i a b,normCutSpatialPartial (fun y=>h y a b) x i=0)
    (H : ∀ a b,ContDiffAt ℝ 2 (fun y=>h y a b) x)
    (inv : ∀ a b,DifferentiableAt ℝ (fun y=>((h y)⁻¹) a b) x)
    (S : ∀ᶠ y in 𝓝 x,∀ a b,h y a b=h y b a) (p q : Fin 3) :
    actualNativePlaneCurv h x p q=actualNativePlaneCurv h x q p :=
  actual_native_spin_normal_Riemann_pair_symmetry h x value normal H inv S _ _ _ _

theorem actual_native_normal_curv_second_skew
    (h : SpatialCov2) (x : SpaceModel) (value : h x=1)
    (normal : ∀ i a b,normCutSpatialPartial (fun y=>h y a b) x i=0)
    (H : ∀ a b,ContDiffAt ℝ 2 (fun y=>h y a b) x)
    (inv : ∀ a b,DifferentiableAt ℝ (fun y=>((h y)⁻¹) a b) x) (i j a b : Ix3) :
    actualNativeSpinMatrixCurvature (actualNativeSpinGamma h) i j x a b=
      -actualNativeSpinMatrixCurvature (actualNativeSpinGamma h) i j x b a := by
  rw [actual_native_spin_normal_Riemann_Hessian h x value normal H inv,
    actual_native_spin_normal_Riemann_Hessian h x value normal H inv]
  ring

theorem actual_native_normal_curv_first_skew
    (h : SpatialCov2) (x : SpaceModel) (value : h x=1)
    (normal : ∀ i a b,normCutSpatialPartial (fun y=>h y a b) x i=0)
    (H : ∀ a b,ContDiffAt ℝ 2 (fun y=>h y a b) x)
    (inv : ∀ a b,DifferentiableAt ℝ (fun y=>((h y)⁻¹) a b) x) (i j a b : Ix3) :
    actualNativeSpinMatrixCurvature (actualNativeSpinGamma h) j i x a b=
      -actualNativeSpinMatrixCurvature (actualNativeSpinGamma h) i j x a b := by
  rw [actual_native_spin_normal_Riemann_Hessian h x value normal H inv,
    actual_native_spin_normal_Riemann_Hessian h x value normal H inv]
  ring

theorem actual_native_normal_scalar_curvature_plane_trace
    (h : SpatialCov2) (x : SpaceModel) (value : h x=1)
    (normal : ∀ i a b,normCutSpatialPartial (fun y=>h y a b) x i=0)
    (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sym : ∀ y a b,h y a b=h y b a)
    (pos : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v) :
    Tod4.actualHorizontalIntrinsicScalar h x=
      -2*(actualNativePlaneCurv h x 0 0+actualNativePlaneCurv h x 1 1+
        actualNativePlaneCurv h x 2 2) := by
  have E (i j : Ix3) :
      endMatrixPair (h x) (endUnitAxis i) (normCutIntrinsicR (normCutIntrinsicGamma h)
        x (endUnitAxis i) (endUnitAxis j) (endUnitAxis j))=
      actualNativeSpinMatrixCurvature (actualNativeSpinGamma h) i j x i j := by
    rw [value,norm_endPair_axis_left,Matrix.one_mulVec]
    exact (actual_native_spin_Gamma_Riemann_matrix_read univ isOpen_univ h x (mem_univ x)
      (fun a b=>(H a b).contDiffOn) (fun y _=>sym y) (fun y _=>pos y) i j j i).symm
  have H₂ (a b : Ix3) : ContDiffAt ℝ 2 (fun y=>h y a b) x :=
    ((H a b).of_le (by simp)).contDiffAt
  have inv (a b : Ix3) : DifferentiableAt ℝ (fun y=>((h y)⁻¹) a b) x :=
    (contDiffOn_univ.mp (actual_native_spin_inverse_h_smooth univ h
      (fun a b=>(H a b).contDiffOn) (fun y _=>sym y) (fun y _=>pos y) a b)).differentiable (by simp) x
  let R (i j a b : Ix3) :=
    actualNativeSpinMatrixCurvature (actualNativeSpinGamma h) i j x a b
  have first (i j a b : Ix3) : R j i a b= -R i j a b :=
    actual_native_normal_curv_first_skew h x value normal H₂ inv i j a b
  have second (i j a b : Ix3) : R i j a b= -R i j b a :=
    actual_native_normal_curv_second_skew h x value normal H₂ inv i j a b
  have diag (i : Ix3) : R i i i i=0 := by linarith only [first i i i i]
  have p01 : actualNativePlaneCurv h x 0 0=R 0 1 1 0 := rfl
  have p02 : actualNativePlaneCurv h x 1 1=R 0 2 2 0 := rfl
  have p12 : actualNativePlaneCurv h x 2 2=R 1 2 2 1 := rfl
  unfold Tod4.actualHorizontalIntrinsicScalar
  simp_rw [E]
  change (∑ i : Ix3,∑ j : Ix3,R i j i j)=_
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,p01,p02,p12,diag,add_zero]
  change 0+(R 0 1 0 1+R 0 2 0 2)+(R 1 0 1 0+(0+R 1 2 1 2)+
    (R 2 0 2 0+R 2 1 2 1))= -2*(R 0 1 1 0+R 0 2 2 0+R 1 2 2 1)
  rw [first 0 1 1 0,first 0 2 2 0,first 1 2 2 1,
    second 0 1 0 1,second 0 2 0 2,second 1 2 1 2]
  ring

#print axioms actual_native_normal_plane_curv_pair_symmetry
#print axioms actual_native_normal_scalar_curvature_plane_trace
end
end EMClassification.Tod3.SpinClifford
