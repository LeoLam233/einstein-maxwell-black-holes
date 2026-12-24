import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HOLDER_PHYSICAL_ACTIVE_AXIS_R5

/-! Local nonlinear Hölder residual from the actual finite written atoms.
The space derivative differentiates the C² height once through its
first-jet slots. It never asks for a third height derivative. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Matrix ContinuousLinearMap
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford EMClassification.Tod3.SwitchedFlux
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
noncomputable section
variable {B X E : Type*} [TopologicalSpace B] [MetricSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 1950000 in
theorem actualFilling_local_Holder_residual_strict_from_same_physical_atoms
    (α : ℝ) (α₀ : 0<α) (u : E) (d M η : ℝ) (d₀ : 0<d) (η₀ : 0<η)
    (a : ActualFillingPhysicalJetAtom→E→actualGraphHolderSubmodule X α)
    (C : ∀ j,ActualFillingHasStrictHolderDerivative α u (a j))
    (ρ σ : actualGraphHolderSubmodule X α)
    (σR : ∀ x,σ.val.1 x= -(1/2:ℝ))
    (margin : ∀ x,
      let P := (actualFillingPhysicalPressurePoly (X:=X) α).eval α (fun j=>a j u)
      d+η≤P.val.1 x ∧ P.val.1 x≤M-η) :
    let P := fun v=>(actualFillingPhysicalPressurePoly (X:=X) α).eval α (fun j=>a j v)
    let Q := fun i v=>(actualFillingPhysicalNumeratorPoly (X:=X) α i).eval α (fun j=>a j v)
    let S := fun _ : actualGraphHolderSubmodule X α=>(ActualFillingHolderPoly.atom (.literal 0) : ActualFillingPhysicalJetPoly X α)
    let DP := fun i v=>((actualFillingPhysicalPressurePoly (X:=X) α).chartDerive α
      (actualFillingPhysicalJetDiff α i) S).eval α (fun j=>a j v)
    let DQ := fun i v=>((actualFillingPhysicalNumeratorPoly (X:=X) α i).chartDerive α
      (actualFillingPhysicalJetDiff α i) S).eval α (fun j=>a j v)
    ∃ R : E→actualGraphHolderSubmodule X α,ActualFillingHasStrictHolderDerivative α u R ∧
      ∀ᶠ v in 𝓝 u,∀ x,
        let r := (Real.sqrt ((P v).val.1 x))⁻¹
        (R v).val.1 x=ρ.val.1 x*(∑ i : Ix3,
          ((DQ i v).val.1 x*r+(Q i v).val.1 x*((-(1/2:ℝ))*r^3)*(DP i v).val.1 x)) := by
  intro P Q S DP DQ
  have P' := actualFillingPhysicalPressurePoly_strict_for_same_Holder_atoms α a u C
  have J (i : Ix3) := actualFillingPhysicalNumeratorAndDerivatives_strict_for_same_Holder_atoms α a u i C
  exact actualFilling_strict_Holder_same_pressure_residual α α₀ u d M η d₀ η₀ P Q DQ DP ρ σ σR
    P' (fun i=>(J i).1) (fun i=>(J i).2.1) (fun i=>(J i).2.2) margin

theorem actualFilling_physical_pressure_and_numerator_differentiable_on_same_chart
    {X' : Type*} [MetricSpace X'] (α : ℝ)
    (G : Cov2) (p : GraphSlopeField) (r : SpaceModel→SpaceTimeModel) (y : SpaceModel)
    (DI : ∀ a b,DifferentiableAt ℝ (fun x=>((G (r x))⁻¹) a b) y)
    (Dρ : DifferentiableAt ℝ (fun x=>Real.sqrt (-(G (r x)).det)) y)
    (Dp : ∀ j,DifferentiableAt ℝ (fun x=>p (r x) j) y)
    (C : actualGraphHolderSubmodule X' α→ℝ) :
    DifferentiableAt ℝ (fun x=>stationaryGraphPressure G p (r x)) y ∧
    ∀ i,DifferentiableAt ℝ (actualFillingNativeGraphNumerator G p r i) y := by
  let U := fun (q : actualGraphHolderSubmodule X' α) (_ : SpaceModel)=>C q
  let D (j : Ix3) := actualFillingPhysicalJetDiff (X:=X') α j
  let E := fun _ : actualGraphHolderSubmodule X' α=>
    (ActualFillingHolderPoly.atom (.literal 0) : ActualFillingPhysicalJetPoly X' α)
  let a := actualFillingWrittenGraphAtom G p r
  have dc (c : actualGraphHolderSubmodule X' α) : DifferentiableAt ℝ (U c) y := differentiableAt_const _
  have qc (c : actualGraphHolderSubmodule X' α) :
      chartDirectional (endUnitAxis (0:Ix3)) (U c) y=(E c).chartRead α a U y := by
    simp [U,E,a,chartDirectional,ActualFillingHolderPoly.chartRead,actualFillingWrittenGraphAtom]
  let V := fun j=>DifferentiableAt ℝ (a j) y ∧
    chartDirectional (endUnitAxis (0:Ix3)) (a j) y=((D 0) j).chartRead α a U y
  have VI (i j : Ix4) : V (.inv i j) := ⟨DI i j,rfl⟩
  have VP (j : Ix3) : V (.slope j) := ⟨Dp j,rfl⟩
  have VR : V .sqrtVolume := ⟨Dρ,rfl⟩
  have V₂ : V (.literal 2) := by
    refine ⟨differentiableAt_const _,?_⟩
    simp [D,a,actualFillingPhysicalJetDiff,actualFillingWrittenGraphAtom,ActualFillingHolderPoly.chartRead,chartDirectional]
  let P := actualFillingPhysicalPressurePoly (X:=X') α
  have ap : P.activeAtoms V := by
    simp only [P,actualFillingPhysicalPressurePoly,actualFillingPhysicalJetPolySum3,
      ActualFillingHolderPoly.activeAtoms,VI,VP,V₂,and_self]
  have hs := (P.chartDerive_reads_only_active_axes α a U (D 0) E y 0 ap dc qc).1
  rw [actualFillingPhysicalPressurePoly_same_original_value] at hs
  refine ⟨hs,?_⟩
  intro i
  let Q := actualFillingPhysicalNumeratorPoly (X:=X') α i
  have aq : Q.activeAtoms V := by
    simp only [Q,actualFillingPhysicalNumeratorPoly,actualFillingPhysicalJetPolySum3,
      ActualFillingHolderPoly.activeAtoms,VI,VP,VR,and_self]
  have k := (Q.chartDerive_reads_only_active_axes α a U (D 0) E y 0 aq dc qc).1
  rw [actualFillingPhysicalNumeratorPoly_same_original_value] at k
  exact k

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_local_Holder_residual_strict_from_same_physical_atoms
#print axioms EMClassification.Tod4.actualFilling_physical_pressure_and_numerator_differentiable_on_same_chart
