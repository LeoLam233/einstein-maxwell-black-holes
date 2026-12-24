import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HOLDER_ACTUAL_PRESSURE_JETS_R4
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HOLDER_POLY_SPARSE_AXIS_RULE_R3

/-! With the same physical read of the actual polynomial jets,
the active-atom rule proves both spatial derivative reads at
order C² in the graph height. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace ContinuousLinearMap
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology BigOperators BoundedContinuousFunction
noncomputable section
variable {X : Type*} [MetricSpace X]

theorem actualFillingPhysicalPressureAndNumerator_axis_read_same_C2_height
    (α : ℝ) (G : Cov2) (p : GraphSlopeField) (r : SpaceModel→SpaceTimeModel)
    (y : SpaceModel) (i : Ix3)
    (DI : ∀ a b,DifferentiableAt ℝ (fun x=>((G (r x))⁻¹) a b) y)
    (Dρ : DifferentiableAt ℝ (fun x=>Real.sqrt (-(G (r x)).det)) y)
    (Dp : ∀ j,DifferentiableAt ℝ (fun x=>p (r x) j) y)
    (C : actualGraphHolderSubmodule X α→ℝ) :
    let U := fun c _=>C c
    let D := actualFillingPhysicalJetDiff (X:=X) α i
    let E := fun _ : actualGraphHolderSubmodule X α=>
       (ActualFillingHolderPoly.atom (.literal 0) : ActualFillingPhysicalJetPoly X α)
    let a := actualFillingWrittenGraphAtom G p r
    chartDirectional (endUnitAxis i) (fun x=>stationaryGraphPressure G p (r x)) y =
      ((actualFillingPhysicalPressurePoly (X:=X) α).chartDerive α D E).chartRead α a U y ∧
    chartDirectional (endUnitAxis i) (actualFillingNativeGraphNumerator G p r i) y =
      ((actualFillingPhysicalNumeratorPoly (X:=X) α i).chartDerive α D E).chartRead α a U y := by
  intro U D E a
  have dc (c : actualGraphHolderSubmodule X α) : DifferentiableAt ℝ (U c) y := differentiableAt_const _
  have qc (c : actualGraphHolderSubmodule X α) :
      chartDirectional (endUnitAxis i) (U c) y=(E c).chartRead α a U y := by
    simp [U,E,a,chartDirectional,ActualFillingHolderPoly.chartRead,actualFillingWrittenGraphAtom]
  let V := fun j=>DifferentiableAt ℝ (a j) y ∧
    chartDirectional (endUnitAxis i) (a j) y=(D j).chartRead α a U y
  have VI (a₀ a₁ : Ix4) : V (.inv a₀ a₁) := ⟨DI a₀ a₁,rfl⟩
  have VP (j : Ix3) : V (.slope j) := ⟨Dp j,rfl⟩
  have Vρ : V .sqrtVolume := ⟨Dρ,rfl⟩
  have V₂ : V (.literal 2) := by
    refine ⟨differentiableAt_const _,?_⟩
    simp [D,a,actualFillingPhysicalJetDiff,actualFillingWrittenGraphAtom,ActualFillingHolderPoly.chartRead,chartDirectional]
  let P := actualFillingPhysicalPressurePoly (X:=X) α
  let Q := actualFillingPhysicalNumeratorPoly (X:=X) α i
  have activeP : P.activeAtoms V := by
    simp only [P,actualFillingPhysicalPressurePoly,actualFillingPhysicalJetPolySum3,
      ActualFillingHolderPoly.activeAtoms,VI,VP,V₂,and_self]
  have activeQ : Q.activeAtoms V := by
    simp only [Q,actualFillingPhysicalNumeratorPoly,actualFillingPhysicalJetPolySum3,
      ActualFillingHolderPoly.activeAtoms,VI,VP,Vρ,and_self]
  have pp := (P.chartDerive_reads_only_active_axes α a U D E y i activeP dc qc).2
  have qp := (Q.chartDerive_reads_only_active_axes α a U D E y i activeQ dc qc).2
  rw [actualFillingPhysicalPressurePoly_same_original_value] at pp
  rw [actualFillingPhysicalNumeratorPoly_same_original_value] at qp
  exact ⟨pp,qp⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFillingPhysicalPressureAndNumerator_axis_read_same_C2_height