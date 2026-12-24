import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HOLDER_POLYNOMIAL_JET_AXIS_R3

/-! Only atoms which occur in the undifferentiated polynomial
need a derivative. In particular, a graph with only C² height
never needs a derivative of its stored Hessian. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace ContinuousLinearMap
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators BoundedContinuousFunction
noncomputable section
variable {I X : Type*} [MetricSpace X]

def ActualFillingHolderPoly.activeAtoms {α : ℝ}
    (p : ActualFillingHolderPoly I X α) (A : I→Prop) : Prop :=
  match p with
  | .atom j => A j
  | .constant _ => True
  | .add u v => u.activeAtoms A ∧ v.activeAtoms A
  | .neg u => u.activeAtoms A
  | .mul u v => u.activeAtoms A ∧ v.activeAtoms A

theorem ActualFillingHolderPoly.chartDerive_reads_only_active_axes
    (α : ℝ) (p : ActualFillingHolderPoly I X α) (a : I→SpaceModel→ℝ)
    (C : actualGraphHolderSubmodule X α→SpaceModel→ℝ)
    (D : I→ActualFillingHolderPoly I X α)
    (E : actualGraphHolderSubmodule X α→ActualFillingHolderPoly I X α)
    (x : SpaceModel) (i : Ix3)
    (h : p.activeAtoms (fun j=>DifferentiableAt ℝ (a j) x ∧
        chartDirectional (endUnitAxis i) (a j) x=(D j).chartRead α a C x))
    (cD : ∀ c,DifferentiableAt ℝ (C c) x)
    (qC : ∀ c,chartDirectional (endUnitAxis i) (C c) x=(E c).chartRead α a C x) :
    DifferentiableAt ℝ (p.chartRead α a C) x ∧
    chartDirectional (endUnitAxis i) (p.chartRead α a C) x=
      (p.chartDerive α D E).chartRead α a C x := by
  induction p with
  | atom j => exact h
  | constant c => exact ⟨cD c,qC c⟩
  | add u v U V =>
    obtain ⟨hU,hV⟩ := h
    obtain ⟨uD,uR⟩ := U hU
    obtain ⟨vD,vR⟩ := V hV
    refine ⟨uD.add vD,?_⟩
    have row : chartDirectional (endUnitAxis i) (u.chartRead α a C+v.chartRead α a C) x=
        chartDirectional (endUnitAxis i) (u.chartRead α a C) x+
          chartDirectional (endUnitAxis i) (v.chartRead α a C) x := by
      unfold chartDirectional
      rw [fderiv_add uD vD,_root_.add_apply]
    change chartDirectional (endUnitAxis i) (u.chartRead α a C+v.chartRead α a C) x=_
    rw [row,uR,vR]
    rfl
  | neg u U =>
    obtain ⟨uD,uR⟩ := U h
    refine ⟨uD.neg,?_⟩
    have row : chartDirectional (endUnitAxis i) (-u.chartRead α a C) x=
        -chartDirectional (endUnitAxis i) (u.chartRead α a C) x := by
      unfold chartDirectional
      rw [uD.hasFDerivAt.neg.fderiv,neg_apply]
    change chartDirectional (endUnitAxis i) (-u.chartRead α a C) x=_
    rw [row,uR]
    rfl
  | mul u v U V =>
    obtain ⟨hU,hV⟩ := h
    obtain ⟨uD,uR⟩ := U hU
    obtain ⟨vD,vR⟩ := V hV
    refine ⟨uD.mul vD,?_⟩
    change chartDirectional (endUnitAxis i) (fun y=>u.chartRead α a C y*v.chartRead α a C y) x=_
    have R := actual_native_spin_scalar_axis_mul (u.chartRead α a C) (v.chartRead α a C) x i uD vD
    change chartDirectional (endUnitAxis i) (fun y=>u.chartRead α a C y*v.chartRead α a C y) x=
      chartDirectional (endUnitAxis i) (u.chartRead α a C) x*v.chartRead α a C x+
        u.chartRead α a C x*chartDirectional (endUnitAxis i) (v.chartRead α a C) x at R
    rw [R,uR,vR]
    rfl

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ActualFillingHolderPoly.chartDerive_reads_only_active_axes