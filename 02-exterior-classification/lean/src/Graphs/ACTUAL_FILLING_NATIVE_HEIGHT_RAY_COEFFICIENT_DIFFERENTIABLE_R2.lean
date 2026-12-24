import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_TRUE_HEIGHT_RAY_COEFFICIENTS_R2
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The affine numerator and two pressure coefficients of the
same actual C² height ray have one written derivative. This is
all the regularity needed for the mixed physical flux limit. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Matrix
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualFilling_true_height_ray_coefficients_differentiable
    (G : Cov2) (p v : GraphSlopeField) (r : SpaceModel→SpaceTimeModel) (y : SpaceModel)
    (I : ∀ i j,DifferentiableAt ℝ (fun x=>((G (r x))⁻¹) i j) y)
    (V : DifferentiableAt ℝ (fun x=>Real.sqrt (-(G (r x)).det)) y)
    (Dp : ∀ j,DifferentiableAt ℝ (fun x=>p (r x) j) y)
    (Dv : ∀ j,DifferentiableAt ℝ (fun x=>v (r x) j) y) :
    (∀ i,DifferentiableAt ℝ (actualFillingNativeNumeratorFirst G v r i) y) ∧
    DifferentiableAt ℝ (actualFillingNativePressureFirst G p v∘r) y ∧
    DifferentiableAt ℝ (actualFillingNativePressureSecond G v∘r) y := by
  let K := fun (i j : Ix4) x=>((G (r x))⁻¹) i j
  let a := fun (j : Ix3) x=>p (r x) j
  let b := fun (j : Ix3) x=>v (r x) j
  have sumD (f : Ix3→SpaceModel→ℝ) (h : ∀ j,DifferentiableAt ℝ (f j) y) :
      DifferentiableAt ℝ (fun x=>∑ j : Ix3,f j x) y := by
    exact DifferentiableAt.fun_sum (u:=(Finset.univ : Finset Ix3)) (fun j _=>h j)
  refine ⟨?_,?_,?_⟩
  · intro i
    change DifferentiableAt ℝ (fun x=>Real.sqrt (-(G (r x)).det)*
      (∑ j : Ix3,K i.succ j.succ x*b j x)) y
    exact V.mul (sumD _ (fun j=>(I _ _).mul (Dv j)))
  · change DifferentiableAt ℝ (fun x=> -2*(∑ i : Ix3,
      ((∑ j : Ix3,K i.succ j.succ x*a j x)-K i.succ 0 x)*b i x)) y
    exact (differentiableAt_const _).mul (sumD _ (fun i=>
      ((sumD _ (fun j=>(I _ _).mul (Dp j))).sub (I _ _)).mul (Dv i)))
  · change DifferentiableAt ℝ (fun x=> -(∑ i : Ix3,∑ j : Ix3,K i.succ j.succ x*b i x*b j x)) y
    exact (sumD _ (fun i=>sumD _ (fun j=>((I _ _).mul (Dv i)).mul (Dv j)))).neg

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_true_height_ray_coefficients_differentiable
