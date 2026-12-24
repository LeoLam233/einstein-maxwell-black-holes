import TOD4_GRAPH_ACTUAL_OUTER_HARMONIC_SHIFT_CANCELLATION_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_CLASSICAL_DRIFT_EXACT_R2

/-! Exact C30R outer-height flat Laplace source on the same
physical graph after the harmonic shift cancellation. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

def actualGraphOuterOrbitLaplacianError (γ : SpatialCov2) (v : SpaceModel→ℝ)
    (x : SpaceModel) : ℝ :=
  ∑ i : Ix3,
    ((∑ j : Ix3,((((1:Matrix Ix3 Ix3 ℝ) i j)-(γ x)⁻¹ i j)*graphCoreHessian v x i j-
      normCutSpatialPartial (fun y=>(γ y)⁻¹ i j) x i*graphDir (endUnitAxis j) v x))-
    (∑ j : Ix3,normCutIntrinsicGamma γ x (endUnitAxis i) (endUnitAxis j) i*
      actualGraphOuterWeightedGradient γ v x j))

theorem actualGraph_outer_same_true_orbit_laplacian_expands
    (γ : SpatialCov2) (v : SpaceModel→ℝ) (x : SpaceModel)
    (aD : ∀ i j,DifferentiableAt ℝ (fun y=>(γ y)⁻¹ i j) x)
    (vD : ∀ j,DifferentiableAt ℝ (graphDir (endUnitAxis j) v) x) :
    (∑ i : Ix3,graphCoreHessian v x i i)=
      actualHorizontalIntrinsicDivergence γ (actualGraphOuterWeightedGradient γ v) x+
        actualGraphOuterOrbitLaplacianError γ v x := by
  let H := fun i j=>graphCoreHessian v x i j
  let B := fun i j=>normCutSpatialPartial (fun y=>(γ y)⁻¹ i j) x i*graphDir (endUnitAxis j) v x
  let A := fun i j=>(γ x)⁻¹ i j*H i j
  let d := fun i=>normCutSpatialPartial (fun y=>actualGraphOuterWeightedGradient γ v y i) x i
  let J := fun i=>∑ j : Ix3,normCutIntrinsicGamma γ x (endUnitAxis i) (endUnitAxis j) i*
    actualGraphOuterWeightedGradient γ v x j
  let E := fun i j=>(((1:Matrix Ix3 Ix3 ℝ) i j)-(γ x)⁻¹ i j)*H i j-B i j
  have Di (i : Ix3) : d i=∑ j : Ix3,(B i j+A i j) := by
    let f : Ix3→SpaceModel→ℝ := fun j y=>(γ y)⁻¹ i j*graphDir (endUnitAxis j) v y
    have D (j : Ix3) : DifferentiableAt ℝ (f j) x := (aD i j).mul (vD j)
    have FD : fderiv ℝ (fun y=>∑ j : Ix3,f j y) x=
        (∑ j : Ix3,fderiv ℝ (f j) x) := fderiv_fun_sum (fun j _=>D j)
    change (fderiv ℝ (fun y=>∑ j : Ix3,f j y) x) (endUnitAxis i)=_
    rw [FD,_root_.sum_apply]
    exact Finset.sum_congr rfl (fun j _=>
      actual_native_spin_scalar_axis_mul (fun y=>(γ y)⁻¹ i j) (graphDir (endUnitAxis j) v)
        x i (aD i j) (vD j))
  have row (i : Ix3) : d i+(∑ j : Ix3,E i j)=H i i := by
    rw [Di,←Finset.sum_add_distrib]
    have f (j : Ix3) : B i j + A i j + E i j=(1:Matrix Ix3 Ix3 ℝ) i j*H i j := by
      dsimp only [E,A]
      ring
    simp_rw [f]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  change (∑ i : Ix3,H i i)=(∑ i : Ix3,(d i+J i))+
    (∑ i : Ix3,((∑ j : Ix3,E i j)-J i))
  rw [←Finset.sum_add_distrib]
  symm
  refine Finset.sum_congr rfl (fun i _=>?_ )
  calc
    _ = d i+(∑ j : Ix3,E i j) := by ring
    _ = H i i := row i

theorem actualGraph_outer_flat_height_source_after_same_harmonic_cancellation
    (γ : SpatialCov2) (v ζ : SpaceModel→ℝ) (θ : SpaceModel→Ix3→ℝ)
    (x : SpaceModel) (ζ₀ : 0<ζ x) (ζd : DifferentiableAt ℝ ζ x)
    (aD : ∀ i j,DifferentiableAt ℝ (fun y=>(γ y)⁻¹ i j) x)
    (vD : ∀ j,DifferentiableAt ℝ (graphDir (endUnitAxis j) v) x)
    :
    let U := actualGraphOuterWeightedGradient γ v
    let B := actualGraphOuterRaisedShift γ θ
    (∀ i,DifferentiableAt ℝ (fun y=>U y i) x) → (∀ i,DifferentiableAt ℝ (fun y=>B y i) x) →
    (actualHorizontalIntrinsicDivergence γ B x=0) →
    (actualHorizontalIntrinsicDivergence γ (fun y i=>ζ y*(U y i+B y i)) x=0) →
    (∑ i : Ix3,graphCoreHessian v x i i)=
      actualGraphOuterOrbitLaplacianError γ v x-
        (∑ i : Ix3,(normCutSpatialPartial ζ x i/ζ x)*(U x i+B x i)) := by
  intro U B uD bD hH hC
  rw [actualGraph_outer_same_true_orbit_laplacian_expands γ v x aD vD]
  change actualHorizontalIntrinsicDivergence γ U x+actualGraphOuterOrbitLaplacianError γ v x=_
  rw [actualGraph_outer_remove_harmonic_shift_divergence γ v ζ θ x ζ₀ ζd U B uD bD hH hC]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_outer_same_true_orbit_laplacian_expands
#print axioms EMClassification.Tod4.actualGraph_outer_flat_height_source_after_same_harmonic_cancellation