import integration_tod3.SpinActualNativeAnnEquationToCube
import integration_tod3.SpinActualNativeCubeL2Transport
import TOD4_GRAPH_ACTUAL_FILLING_ZERO_WEAK_LOCAL_CONSTANT_R3

/-! The actual three-coordinate weak test is transported to the
same product Lebesgue cube used by the filling compactness and
elliptic proofs. It retains precisely the original coordinate axis. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinCompactness EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualFilling_native_cube_same_scalar_test
    (O : Opens SpaceModel) (φ : CubePoint→ℝ)
    (P : SmoothLocalTest (actualCubeImageOpen O O.isOpen) φ) :
    SmoothLocalTest O (φ ∘ actualSpaceCubeCL) := by
  let L := actualSpaceCubeCL
  let K := L.symm '' tsupport φ
  have cK : IsCompact K := P.2.1.image L.symm.continuous
  have TK : K⊆O := by
    rintro _ ⟨y,hy,rfl⟩
    exact P.2.2 hy
  have S : tsupport (φ ∘ L)⊆K := by
    apply closure_minimal _ cK.isClosed
    intro x hx
    refine ⟨L x,subset_tsupport _ ?_,L.symm_apply_apply x⟩
    simpa only [Function.mem_support,Function.comp_apply] using hx
  exact ⟨P.1.comp L.contDiff,cK.of_isClosed_subset (isClosed_tsupport _) S,S.trans TK⟩

theorem actualFilling_native_cube_same_weak_derivative
    (O : Opens SpaceModel) (u g : SpaceModel→ℝ) (i : Ix3)
    (D : TestedWeakDerivative (volume : Measure SpaceModel) O (endUnitAxis i) u g) :
    TestedWeakDerivative cubeLebesgue (actualCubeImageOpen O O.isOpen) (cubeCoordinate i)
      (u ∘ actualSpaceCubeCL.symm) (g ∘ actualSpaceCubeCL.symm) := by
  intro φ hp
  let L := actualSpaceCubeCL
  let p := φ ∘ L
  have V (x : SpaceModel) :
      chartDirectional (endUnitAxis i) p x=chartDirectional (cubeCoordinate i) φ (L x) := by
    have h := ((hp.1.differentiable (by simp) (L x)).hasFDerivAt).comp x L.hasFDerivAt
    change fderiv ℝ p x (endUnitAxis i)=fderiv ℝ φ (L x) (cubeCoordinate i)
    rw [h.fderiv,ContinuousLinearMap.comp_apply]
    exact congrArg (fun a=>fderiv ℝ φ (L x) a) (actual_native_axis_maps_to_spin_axis i)
  let a := fun y=>φ y*g (L.symm y)
  let b := fun y=>chartDirectional (cubeCoordinate i) φ y*u (L.symm y)
  change (∫ y,a y ∂cubeLebesgue)= -(∫ y,b y ∂cubeLebesgue)
  rw [←actual_spaceCubeEquiv_preserves_volume.integral_comp' a,
    ←actual_spaceCubeEquiv_preserves_volume.integral_comp' b]
  have eqL : (actualSpaceCubeEquiv : SpaceModel→CubePoint)=L :=
    funext actual_spaceCubeEquiv_sameCL
  rw [eqL]
  have aR : a ∘ L = fun x=>p x*g x := by
    funext x
    change φ (L x)*g (L.symm (L x))=φ (L x)*g x
    rw [L.symm_apply_apply]
  have bR : b ∘ L = fun x=>chartDirectional (endUnitAxis i) p x*u x := by
    funext x
    change chartDirectional (cubeCoordinate i) φ (L x)*u (L.symm (L x))=_
    rw [L.symm_apply_apply,←V]
  change (∫ x,(a ∘ L) x) = -(∫ x,(b ∘ L) x)
  rw [aR,bR]
  exact D p (actualFilling_native_cube_same_scalar_test O φ hp)

theorem actualFilling_native_cube_same_scalar_memLp
    (O : Opens SpaceModel) (u : SpaceModel→ℝ)
    (P : MemLp u 2 ((volume : Measure SpaceModel).restrict O)) :
    MemLp (u∘actualSpaceCubeCL.symm) 2
      (cubeLebesgue.restrict (actualCubeImageOpen O O.isOpen)) := by
  let Q := actualCubeImageOpen O O.isOpen
  have E (y : CubePoint) : actualSpaceCubeEquiv.symm y=actualSpaceCubeCL.symm y := by
    apply actualSpaceCubeCL.injective
    rw [←actual_spaceCubeEquiv_sameCL,actualSpaceCubeEquiv.apply_symm_apply,actualSpaceCubeCL.apply_symm_apply]
  have H : actualSpaceCubeEquiv ⁻¹' (Q:Set CubePoint)=(O:Set SpaceModel) := by
    ext x
    change actualSpaceCubeCL.symm (actualSpaceCubeEquiv x)∈O↔x∈O
    rw [actual_spaceCubeEquiv_sameCL,actualSpaceCubeCL.symm_apply_apply]
  have M := actual_cube_restricted_measure_equiv_symm Q Q.isOpen.measurableSet
  rw [H] at M
  simpa only [Function.comp_def,E] using P.comp_measurePreserving M

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_cube_same_scalar_test
#print axioms EMClassification.Tod4.actualFilling_native_cube_same_weak_derivative
#print axioms EMClassification.Tod4.actualFilling_native_cube_same_scalar_memLp