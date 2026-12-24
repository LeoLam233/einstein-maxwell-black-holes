import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HOLDER_POLYNOMIAL_JET_ALGEBRA_R2
import integration_tod3.SpinActualNativeSpinCurrent

/-! Exact spatial product rule for the same local Holder
polynomial. The atomic derivative data are the genuine chart
first jets of the metric and second jets of the height. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace ContinuousLinearMap
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology BigOperators BoundedContinuousFunction
noncomputable section
variable {I X : Type*} [MetricSpace X]

def ActualFillingHolderPoly.chartRead (α : ℝ)
    (p : ActualFillingHolderPoly I X α) (a : I→SpaceModel→ℝ)
    (C : actualGraphHolderSubmodule X α→SpaceModel→ℝ) : SpaceModel→ℝ :=
  match p with
  | .atom j => a j
  | .constant c => C c
  | .add u v => u.chartRead α a C+v.chartRead α a C
  | .neg u => -u.chartRead α a C
  | .mul u v => u.chartRead α a C*v.chartRead α a C

def ActualFillingHolderPoly.chartDerive (α : ℝ)
    (p : ActualFillingHolderPoly I X α) (A : I→ActualFillingHolderPoly I X α)
    (C : actualGraphHolderSubmodule X α→ActualFillingHolderPoly I X α) :
    ActualFillingHolderPoly I X α :=
  match p with
  | .atom j => A j
  | .constant c => C c
  | .add u v => .add (u.chartDerive α A C) (v.chartDerive α A C)
  | .neg u => .neg (u.chartDerive α A C)
  | .mul u v => .add (.mul (u.chartDerive α A C) v) (.mul u (v.chartDerive α A C))

theorem ActualFillingHolderPoly.chartRead_matches_HolderEval
    (α : ℝ) (p : ActualFillingHolderPoly I X α)
    (a : I→actualGraphHolderSubmodule X α) (b : I→SpaceModel→ℝ)
    (C : actualGraphHolderSubmodule X α→SpaceModel→ℝ) (u : X) (y : SpaceModel)
    (hA : ∀ j,b j y=(a j).val.1 u) (hC : ∀ c,C c y=c.val.1 u) :
    p.chartRead α b C y=(p.eval α a).val.1 u := by
  rw [p.eval_same_value]
  induction p with
  | atom j => exact hA j
  | constant c => exact hC c
  | add l r L R =>
    change l.chartRead α b C y+r.chartRead α b C y=_
    rw [L,R]
    rfl
  | neg l L =>
    change -l.chartRead α b C y=_
    rw [L]
    rfl
  | mul l r L R =>
    change l.chartRead α b C y*r.chartRead α b C y=_
    rw [L,R]
    rfl

theorem ActualFillingHolderPoly.chartDerive_reads_same_chart_axis
    (α : ℝ) (p : ActualFillingHolderPoly I X α)
    (a : I→SpaceModel→ℝ) (C : actualGraphHolderSubmodule X α→SpaceModel→ℝ)
    (D : I→ActualFillingHolderPoly I X α)
    (E : actualGraphHolderSubmodule X α→ActualFillingHolderPoly I X α)
    (x : SpaceModel) (i : Ix3)
    (aD : ∀ j,DifferentiableAt ℝ (a j) x)
    (cD : ∀ c,DifferentiableAt ℝ (C c) x)
    (qa : ∀ j,chartDirectional (endUnitAxis i) (a j) x=(D j).chartRead α a C x)
    (qC : ∀ c,chartDirectional (endUnitAxis i) (C c) x=(E c).chartRead α a C x) :
    DifferentiableAt ℝ (p.chartRead α a C) x ∧
    chartDirectional (endUnitAxis i) (p.chartRead α a C) x=
      (p.chartDerive α D E).chartRead α a C x := by
  induction p with
  | atom j => exact ⟨aD j,qa j⟩
  | constant c => exact ⟨cD c,qC c⟩
  | add u v U V =>
    refine ⟨U.1.add V.1,?_⟩
    have row : chartDirectional (endUnitAxis i) (u.chartRead α a C+v.chartRead α a C) x=
        chartDirectional (endUnitAxis i) (u.chartRead α a C) x+
          chartDirectional (endUnitAxis i) (v.chartRead α a C) x := by
      unfold chartDirectional
      rw [fderiv_add U.1 V.1,_root_.add_apply]
    change chartDirectional (endUnitAxis i) (u.chartRead α a C+v.chartRead α a C) x=_
    rw [row,U.2,V.2]
    rfl
  | neg u U =>
    refine ⟨U.1.neg,?_⟩
    have row : chartDirectional (endUnitAxis i) (-u.chartRead α a C) x=
        -chartDirectional (endUnitAxis i) (u.chartRead α a C) x := by
      unfold chartDirectional
      rw [U.1.hasFDerivAt.neg.fderiv,neg_apply]
    change chartDirectional (endUnitAxis i) (-u.chartRead α a C) x=_
    rw [row,U.2]
    rfl
  | mul u v U V =>
    refine ⟨U.1.mul V.1,?_⟩
    change chartDirectional (endUnitAxis i) (fun y=>u.chartRead α a C y*v.chartRead α a C y) x=_
    have R := actual_native_spin_scalar_axis_mul (u.chartRead α a C) (v.chartRead α a C) x i U.1 V.1
    change chartDirectional (endUnitAxis i) (fun y=>u.chartRead α a C y*v.chartRead α a C y) x=
      chartDirectional (endUnitAxis i) (u.chartRead α a C) x*v.chartRead α a C x+
        u.chartRead α a C x*chartDirectional (endUnitAxis i) (v.chartRead α a C) x at R
    rw [R,U.2,V.2]
    rfl

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ActualFillingHolderPoly.chartDerive_reads_same_chart_axis
