import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HOLDER_POLYNOMIAL_JET_AXIS_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_NONLINEAR_WRITTEN_JET_FORMULA_R4

/-! A fixed true stationary chart uses only the written inverse
metric, its first jet, the Lorentz density and its first jet,
and the height's genuine first/second jets. Its pressure,
numerator, and axis derivatives are the same polynomials in
the Sobolev/pointwise and large Hölder representations. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace ContinuousLinearMap
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology BigOperators BoundedContinuousFunction
noncomputable section
variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

inductive ActualFillingPhysicalJetAtom
  | literal : ℝ→ActualFillingPhysicalJetAtom
  | inv : Ix4→Ix4→ActualFillingPhysicalJetAtom
  | invAxis : Ix3→Ix4→Ix4→ActualFillingPhysicalJetAtom
  | sqrtVolume : ActualFillingPhysicalJetAtom
  | volumeAxis : Ix3→ActualFillingPhysicalJetAtom
  | slope : Ix3→ActualFillingPhysicalJetAtom
  | slopeAxis : Ix3→Ix3→ActualFillingPhysicalJetAtom

abbrev ActualFillingPhysicalJetPoly (X : Type*) [MetricSpace X] (α : ℝ) :=
  ActualFillingHolderPoly ActualFillingPhysicalJetAtom X α

def actualFillingPhysicalJetPolySum3 (α : ℝ)
    (f : Ix3→ActualFillingPhysicalJetPoly X α) : ActualFillingPhysicalJetPoly X α :=
  .add (.add (f 0) (f 1)) (f 2)

def actualFillingPhysicalPressurePoly (α : ℝ) : ActualFillingPhysicalJetPoly X α :=
  let lin := actualFillingPhysicalJetPolySum3 α (fun i=>
    .mul (.atom (.inv 0 i.succ)) (.atom (.slope i)))
  let quad := actualFillingPhysicalJetPolySum3 α (fun i=>
    actualFillingPhysicalJetPolySum3 α (fun j=>
      .mul (.mul (.atom (.inv i.succ j.succ)) (.atom (.slope i))) (.atom (.slope j))))
  .add (.neg (.atom (.inv 0 0))) (.add (.mul (.atom (.literal 2)) lin) (.neg quad))

def actualFillingPhysicalNumeratorPoly (α : ℝ) (i : Ix3) : ActualFillingPhysicalJetPoly X α :=
  .mul (.atom .sqrtVolume) (.add
    (actualFillingPhysicalJetPolySum3 α (fun j=>.mul (.atom (.inv i.succ j.succ)) (.atom (.slope j))))
    (.neg (.atom (.inv i.succ 0))))

def actualFillingPhysicalJetDiff (α : ℝ) (i : Ix3) : ActualFillingPhysicalJetAtom→ActualFillingPhysicalJetPoly X α
  | .inv j k => .atom (.invAxis i j k)
  | .sqrtVolume => .atom (.volumeAxis i)
  | .slope j => .atom (.slopeAxis i j)
  | _ => .atom (.literal 0)

def actualFillingWrittenGraphAtom
    (G : Cov2) (p : GraphSlopeField) (r : SpaceModel→SpaceTimeModel)
    (j : ActualFillingPhysicalJetAtom) : SpaceModel→ℝ :=
  match j with
  | .literal a => fun _=>a
  | .inv i j => fun y=>((G (r y))⁻¹) i j
  | .invAxis k i j => chartDirectional (endUnitAxis k) (fun y=>((G (r y))⁻¹) i j)
  | .sqrtVolume => fun y=>Real.sqrt (-(G (r y)).det)
  | .volumeAxis k => chartDirectional (endUnitAxis k) (fun y=>Real.sqrt (-(G (r y)).det))
  | .slope i => fun y=>p (r y) i
  | .slopeAxis k i => chartDirectional (endUnitAxis k) (fun y=>p (r y) i)

theorem actualFillingPhysicalPressurePoly_same_original_value
    (α : ℝ) (G : Cov2) (p : GraphSlopeField) (r : SpaceModel→SpaceTimeModel)
    (C : actualGraphHolderSubmodule X α→SpaceModel→ℝ) :
    (actualFillingPhysicalPressurePoly (X:=X) α).chartRead α (actualFillingWrittenGraphAtom G p r) C=
      fun y=>stationaryGraphPressure G p (r y) := by
  funext y
  simp only [actualFillingPhysicalPressurePoly,actualFillingPhysicalJetPolySum3,ActualFillingHolderPoly.chartRead,
    actualFillingWrittenGraphAtom,Pi.add_apply,Pi.mul_apply,Pi.neg_apply,stationaryGraphPressure,Fin.sum_univ_three]
  ring

theorem actualFillingPhysicalNumeratorPoly_same_original_value
    (α : ℝ) (G : Cov2) (p : GraphSlopeField) (r : SpaceModel→SpaceTimeModel)
    (C : actualGraphHolderSubmodule X α→SpaceModel→ℝ) (i : Ix3) :
    (actualFillingPhysicalNumeratorPoly (X:=X) α i).chartRead α (actualFillingWrittenGraphAtom G p r) C=
      actualFillingNativeGraphNumerator G p r i := by
  funext y
  simp only [actualFillingPhysicalNumeratorPoly,actualFillingPhysicalJetPolySum3,ActualFillingHolderPoly.chartRead,
    actualFillingWrittenGraphAtom,Pi.add_apply,Pi.mul_apply,Pi.neg_apply,actualFillingNativeGraphNumerator,Fin.sum_univ_three]
  ring

theorem actualFillingPhysicalPressurePoly_strict_for_same_Holder_atoms
    (α : ℝ) (r : ActualFillingPhysicalJetAtom→E→actualGraphHolderSubmodule X α) (u : E)
    (H : ∀ j,ActualFillingHasStrictHolderDerivative α u (r j)) :
    ActualFillingHasStrictHolderDerivative α u
      (fun u=>(actualFillingPhysicalPressurePoly (X:=X) α).eval α (fun j=>r j u)) :=
  (actualFillingPhysicalPressurePoly (X:=X) α).eval_has_same_strict_derivative α r u H

theorem actualFillingPhysicalNumeratorAndDerivatives_strict_for_same_Holder_atoms
    (α : ℝ) (r : ActualFillingPhysicalJetAtom→E→actualGraphHolderSubmodule X α) (u : E) (i : Ix3)
    (H : ∀ j,ActualFillingHasStrictHolderDerivative α u (r j)) :
    let C := fun _ : actualGraphHolderSubmodule X α=>(ActualFillingHolderPoly.atom (.literal 0) : ActualFillingPhysicalJetPoly X α)
    let Q := actualFillingPhysicalNumeratorPoly (X:=X) α i
    let P := actualFillingPhysicalPressurePoly (X:=X) α
    ActualFillingHasStrictHolderDerivative α u (fun v=>Q.eval α (fun j=>r j v)) ∧
      ActualFillingHasStrictHolderDerivative α u
        (fun v=>(Q.chartDerive α (actualFillingPhysicalJetDiff α i) C).eval α (fun j=>r j v)) ∧
      ActualFillingHasStrictHolderDerivative α u
        (fun v=>(P.chartDerive α (actualFillingPhysicalJetDiff α i) C).eval α (fun j=>r j v)) := by
  intro C Q P
  exact ⟨Q.eval_has_same_strict_derivative α r u H,
    (Q.chartDerive α _ C).eval_has_same_strict_derivative α r u H,
    (P.chartDerive α _ C).eval_has_same_strict_derivative α r u H⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFillingPhysicalPressurePoly_same_original_value
#print axioms EMClassification.Tod4.actualFillingPhysicalNumeratorPoly_same_original_value
#print axioms EMClassification.Tod4.actualFillingPhysicalNumeratorAndDerivatives_strict_for_same_Holder_atoms
