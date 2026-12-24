import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_SAME_CLASSICAL_DIVERGENCE_R3
import TOD4_SCHAUDER_ACTUAL_DRIFT_PHYSICAL_UNIFORM_HESSIAN
import integration_tod3.SpinActualNativeSpinCurrent

/-! The same strong physical divergence equation supplies
the exact written nondivergence equation used by the original
interior estimate. The first-order drift is the actual
derivative of the same coefficient, not a frozen substitute. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Matrix
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualFilling_true_written_drift_from_same_classical_equation
    (O : Opens SpaceModel) (a : SpaceModel→Matrix Ix3 Ix3 ℝ)
    (aC : ∀ i j,ContDiffOn ℝ 1 (fun y=>a y i j) O)
    (q f : SpaceModel→ℝ) (qC : ContDiffOn ℝ 2 q O)
    (E : ∀ x∈O,∑ i : Ix3,∑ j : Ix3,chartDirectional (endUnitAxis i)
      (fun y=>a y i j*chartDirectional (endUnitAxis j) q y) x=f x) :
    let b := fun j y=>∑ i : Ix3,chartDirectional (endUnitAxis i) (fun z=>a z i j) y
    ∀ x∈O,actualNewtonMatrixContraction a (graphCoreHessian q) x=
      actualGraphDriftCorrectedLoad f b q x := by
  intro b x hx
  have pD (j : Ix3) : DifferentiableAt ℝ (chartDirectional (endUnitAxis j) q) x :=
    (((qC.fderiv_of_isOpen O.isOpen (m:=1) (by norm_num)).clm_apply
      contDiffOn_const).contDiffAt (O.isOpen.mem_nhds hx)).differentiableAt (by norm_num)
  have aD (i j : Ix3) : DifferentiableAt ℝ (fun y=>a y i j) x :=
    ((aC i j).contDiffAt (O.isOpen.mem_nhds hx)).differentiableAt (by norm_num)
  have P (i j : Ix3) :
      chartDirectional (endUnitAxis i) (fun y=>a y i j*chartDirectional (endUnitAxis j) q y) x=
      chartDirectional (endUnitAxis i) (fun y=>a y i j) x*graphDir (endUnitAxis j) q x+
        a x i j*graphCoreHessian q x i j :=
    actual_native_spin_scalar_axis_mul (fun y=>a y i j) (chartDirectional (endUnitAxis j) q)
      x i (aD i j) (pD j)
  have R := E x hx
  simp only [P,Finset.sum_add_distrib] at R
  have drift :
      (∑ i : Ix3,∑ j : Ix3,chartDirectional (endUnitAxis i) (fun y=>a y i j) x*
        graphDir (endUnitAxis j) q x)=
      ∑ j : Ix3,b j x*graphDir (endUnitAxis j) q x := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    change _=(∑ i : Ix3,chartDirectional (endUnitAxis i) (fun y=>a y i j) x)*
      graphDir (endUnitAxis j) q x
    exact (Finset.sum_mul ..).symm
  rw [drift] at R
  unfold actualNewtonMatrixContraction actualGraphDriftCorrectedLoad
  linarith only [R]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_true_written_drift_from_same_classical_equation