import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_REAL_AXIS_R8

/-! Read the full first and second actual coordinate differentials
of the same Hölder jet. No closed derivative supplied as separate
data survives in the interior without this scalar readback. -/
namespace EMClassification.Tod4
open Set Filter Function Metric MeasureTheory TopologicalSpace
open scoped Topology BigOperators
noncomputable section

theorem actualFilling_holder_full_derivative_from_written_axis_tests
    {S : Set SpaceModel} (α : ℝ) (α₀ : 0<α)
    (u : actualGraphHolderSubmodule S α) (G : Ix3→actualGraphHolderSubmodule S α)
    (axis : ∀ (y : SpaceModel) (h : y∈interior S),∀ i : Ix3,
      HasDerivAt (fun t : ℝ=>actualFillingHolderWriteValue α u (y+t • endUnitAxis i))
        ((G i).val.1 ⟨y,interior_subset h⟩) 0)
    (x : SpaceModel) (xS : x∈interior S) :
    HasFDerivAt (actualFillingHolderWriteValue α u)
      (actualGraphDerivativeAssemble (fun y i=>actualFillingHolderWriteValue α (G i) y) x) x := by
  classical
  obtain ⟨r,r₀,rS⟩ := Metric.isOpen_iff.mp isOpen_interior x xS
  let C := ∑ i : Ix3,‖G i‖
  have C₀ : 0≤C := Finset.sum_nonneg (fun i _=>norm_nonneg (G i))
  have one (i : Ix3) : ‖G i‖≤C := Finset.single_le_sum (fun j _=>norm_nonneg (G j)) (Finset.mem_univ i)
  refine actualGraph_full_derivative_from_same_partial_holder _ _ x r C α r₀ C₀ α₀ ?_ ?_
  · intro y hy i
    have hyS : y∈S := interior_subset (rS hy)
    have h := axis y (rS hy) i
    change HasDerivAt _ (actualFillingHolderWriteValue α (G i) y) 0
    rw [actualFillingHolderWriteValue,dite_eq_left hyS]
    exact h
  · intro y hy i
    have hyS : y∈S := interior_subset (rS hy)
    have hxS : x∈S := interior_subset xS
    change |actualFillingHolderWriteValue α (G i) y-actualFillingHolderWriteValue α (G i) x|≤_
    simp only [actualFillingHolderWriteValue,dite_eq_left hyS,dite_eq_left hxS,←dist_eq_norm]
    exact (actualGraphHolder_carries_same_holder_seminorm S α (G i) ⟨y,hyS⟩ ⟨x,hxS⟩).trans
      (mul_le_mul_of_nonneg_right (one i) (Real.rpow_nonneg dist_nonneg _))

theorem actualFilling_closed_holder_chart_full_differentials
    {S : Set SpaceModel} (α : ℝ) (α₀ : 0<α) (j : ActualFillingClosedHolderJet S α)
    (x : SpaceModel) (xS : x∈interior S) :
    HasFDerivAt (actualFillingHolderWriteValue α j.val.1)
      (actualGraphDerivativeAssemble (fun y i=>actualFillingHolderWriteValue α (actualFillingLocalHolderFirst S α i j.val) y) x) x ∧
    ∀ i,HasFDerivAt (actualFillingHolderWriteValue α (actualFillingLocalHolderFirst S α i j.val))
      (actualGraphDerivativeAssemble (fun y k=>actualFillingHolderWriteValue α (actualFillingLocalHolderSecond S α i k j.val) y) x) x := by
  refine ⟨actualFilling_holder_full_derivative_from_written_axis_tests α α₀ _ _
    (fun y h i=>actualFilling_closed_holder_chart_first_axis_actual α j y h i) x xS,?_⟩
  intro i
  exact actualFilling_holder_full_derivative_from_written_axis_tests α α₀ _ _
    (fun y h k=>actualFilling_closed_holder_chart_second_axis_actual α j y h i k) x xS

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_holder_full_derivative_from_written_axis_tests
#print axioms EMClassification.Tod4.actualFilling_closed_holder_chart_full_differentials
