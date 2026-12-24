import integration_tod3.SpinActualNativeDiracTensorHessian
import integration_tod3.SpinActualNativeFullScalarCurvature

/-! Actual orthonormal spin-curvature slots at an arbitrary point,
using the same tensor Hessian and the actual inverse-metric frame.
The commutator and its scalar-plane trace come from the true h. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter SpinCompactness
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNativeOrthoSpinFirst
    (h : SpatialCov2) (z : SpaceModel→Spin) (x : SpaceModel) (a : Ix3) : Spin :=
  ∑ i : Ix3,actualSpinFrame (h x) i a • actualNativeSpinCov h i z x

def actualNativeOrthoSpinSecond
    (h : SpatialCov2) (z : SpaceModel→Spin) (x : SpaceModel) (a b : Ix3) : Spin :=
  ∑ i : Ix3,∑ j : Ix3,(actualSpinFrame (h x) i a*actualSpinFrame (h x) j b) •
    actualNativeSpinTensorHessian h z x i j

def actualNativeSkewReadLinear : SpinRealMatrix→ₗ[ℝ] Tangent where
  toFun := actualSpinSkewCoefficients
  map_add' := by
    intro A B
    funext i
    fin_cases i <;> rfl
  map_smul' := by
    intro r A
    funext i
    fin_cases i <;> rfl

def actualNativeSpinLiftFromVector (z : Spin) : Tangent→ₗ[ℝ] Spin where
  toFun := fun v=>writtenSpinConnection v z
  map_add' := fun v w=>by
    funext i
    fin_cases i <;> apply Complex.ext <;> unfold writtenSpinConnection <;> spin_components
  map_smul' := fun r v=>by
    funext i
    fin_cases i <;> apply Complex.ext <;> unfold writtenSpinConnection <;> spin_components

theorem actual_native_spin_Gamma_torsion_free
    (h : SpatialCov2) (x : SpaceModel) (s : ∀ y a b,h y a b=h y b a)
    (i j k : Ix3) :
    actualNativeSpinGamma h i x k j=actualNativeSpinGamma h j x k i := by
  change normCutIntrinsicGamma h x (endUnitAxis i) (endUnitAxis j) k=
    normCutIntrinsicGamma h x (endUnitAxis j) (endUnitAxis i) k
  rw [norm_original_true_spatial_Christoffel_axes,norm_original_true_spatial_Christoffel_axes]
  apply Finset.sum_congr rfl
  intro l _
  have E : (fun y=>h y i j)=(fun y=>h y j i) := funext (fun y=>s y i j)
  rw [E]
  ring

theorem actual_native_spin_tensor_Hessian_commutator
    (h : SpatialCov2) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sy : ∀ y a b,h y a b=h y b a)
    (po : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (z : SpaceModel→Spin) (Z : ∀ a,ContDiff ℝ ∞ (fun y=>z y a))
    (x : SpaceModel) (i j : Ix3) :
    actualNativeSpinTensorHessian h z x i j-actualNativeSpinTensorHessian h z x j i=
      writtenSpinConnection (actualSpinSkewCoefficients
        (actualSpinCoframe (h x)*actualNativeOriginalRiemannMatrix h i j x*actualSpinFrame (h x))) (z x) := by
  have K := actual_physical_cube_spin_curvature_lift h H sy po (fun y=>z (actualSpaceCubeCL.symm y))
    (fun a=>(Z a).comp actualSpaceCubeCL.symm.contDiff) i j x
  rw [actual_native_spin_cov_twice_transport h H sy po z Z,
    actual_native_spin_cov_twice_transport h H sy po z Z,actualSpaceCubeCL.symm_apply_apply] at K
  rw [←K]
  unfold actualNativeSpinTensorHessian
  simp_rw [show ∀ k,actualNativeSpinGamma h j x k i=actualNativeSpinGamma h i x k j
    from fun k=>actual_native_spin_Gamma_torsion_free h x sy j i k]
  abel

theorem actual_native_ortho_spin_Hessian_commutator
    (h : SpatialCov2) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sy : ∀ y a b,h y a b=h y b a)
    (po : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (z : SpaceModel→Spin) (Z : ∀ a,ContDiff ℝ ∞ (fun y=>z y a))
    (x : SpaceModel) (a b : Ix3) :
    actualNativeOrthoSpinSecond h z x a b-actualNativeOrthoSpinSecond h z x b a=
      writtenSpinConnection (actualSpinSkewCoefficients (actualNativeFramePlaneCurvatureMatrix h x a b)) (z x) := by
  let F := actualSpinFrame (h x)
  let P := actualSpinCoframe (h x)
  let N := actualNativeSpinTensorHessian h z x
  let C := fun i j=>P*actualNativeOriginalRiemannMatrix h i j x*F
  let L := (actualNativeSpinLiftFromVector (z x)).comp actualNativeSkewReadLinear
  have E :
      (∑ i : Ix3,∑ j : Ix3,(F i b*F j a) • N i j)=
        ∑ i : Ix3,∑ j : Ix3,(F i a*F j b) • N j i := by
    rw [Finset.sum_comm (f:=fun i j : Ix3=>(F i b*F j a) • N i j)]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm]
  change (∑ i : Ix3,∑ j : Ix3,(F i a*F j b) • N i j)-
    (∑ i : Ix3,∑ j : Ix3,(F i b*F j a) • N i j)=
      L (∑ i : Ix3,∑ j : Ix3,(F i a*F j b) • C i j)
  rw [E,←Finset.sum_sub_distrib,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_sub_distrib,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [←smul_sub,map_smul]
  exact congrArg (fun q : Spin=>(F i a*F j b) • q)
    (actual_native_spin_tensor_Hessian_commutator h H sy po z Z x i j)

theorem actual_native_arbitrary_chart_scalar_plane_trace
    (h : SpatialCov2) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sy : ∀ y a b,h y a b=h y b a)
    (po : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v) (x : SpaceModel) :
    actualNativeFullScalarCurvature h x=
      -2*(actualNativeFullPlaneCurvature h x 0 0+actualNativeFullPlaneCurvature h x 1 1+
        actualNativeFullPlaneCurvature h x 2 2) := by
  let C := actualNativeFramePlaneCurvatureMatrix h x
  have K (a b : Ix3) := actual_native_frame_plane_curvature_both_pairs_skew h H sy po x a b
  have first (a b i j : Ix3) : C b a i j= -C a b i j := congrArg (fun M : SpinRealMatrix=>M i j) (K a b).1
  have second (a b i j : Ix3) : C a b j i= -C a b i j := congrArg (fun M : SpinRealMatrix=>M i j) (K a b).2
  have diag (i : Ix3) : C i i i i=0 := by linarith only [first i i i i]
  rw [actual_native_true_scalar_curvature_frame_trace h x (sy x) (po x)]
  change (∑ i : Ix3,∑ j : Ix3,C i j i j)= -2*(C 0 1 1 0+C 0 2 2 0+C 1 2 2 1)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,diag,add_zero]
  change 0+(C 0 1 0 1+C 0 2 0 2)+(C 1 0 1 0+(0+C 1 2 1 2)+
    (C 2 0 2 0+C 2 1 2 1))= -2*(C 0 1 1 0+C 0 2 2 0+C 1 2 2 1)
  rw [first 0 1 1 0,first 0 2 2 0,first 1 2 2 1,
    second 0 1 1 0,second 0 2 2 0,second 1 2 2 1]
  ring

#print axioms actual_native_spin_tensor_Hessian_commutator
#print axioms actual_native_ortho_spin_Hessian_commutator
#print axioms actual_native_arbitrary_chart_scalar_plane_trace
end
end EMClassification.Tod3.SpinClifford
