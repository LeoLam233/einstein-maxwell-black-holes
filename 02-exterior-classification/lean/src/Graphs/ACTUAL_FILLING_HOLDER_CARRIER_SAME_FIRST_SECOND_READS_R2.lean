import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_TRUE_GLOBAL_C2_FROM_CARRIER_R3

/-! Read the original first and second coordinate derivatives
of the normalized physical height from the exact large Hölder
chart carrier. The statement is on the true chart interiors
and uses the manuscript's derivative ordering. -/
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
noncomputable section

theorem actualFilling_closed_jet_assembled_axis_evaluation
    (v : SpaceModel→Ix3→ℝ) (y : SpaceModel) (i : Ix3) :
    actualGraphDerivativeAssemble v y (endUnitAxis i)=v y i := by
  rw [actualGraphDerivativeAssemble_reads,Finset.sum_eq_single i]
  · rw [show endUnitAxis i i=1 from by simp [endUnitAxis],one_mul]
  · intro j _ hj
    rw [show endUnitAxis i j=0 from by simp [endUnitAxis,Ne.symm hj],zero_mul]
  · simp

variable {B ι : Type*} [TopologicalSpace B]

set_option maxHeartbeats 1350000 in
theorem actualFilling_true_first_second_rows_of_same_normalized_holder_chart
    (A : ActualFillingHolderAtlas B ι) (α : ℝ) (α₀ : 0<α)
    (x₀ : B) (u : ActualFillingNormalizedHolderDomain A α x₀)
    (p : ι) (y : SpaceModel) (Y : y∈interior (A.core p)) :
    let f := u.val.1∘(A.chart p).symm
    (∀ i,graphDir (endUnitAxis i) f y=
      (actualFillingLocalHolderFirst (A.core p) α i (u.val.2 p).val).val.1 ⟨y,interior_subset Y⟩) ∧
      ∀ i j,graphCoreHessian f y i j=
        (actualFillingLocalHolderSecond (A.core p) α j i (u.val.2 p).val).val.1 ⟨y,interior_subset Y⟩ := by
  intro f
  let U := u.val.2 p
  let f₀ := actualFillingHolderWriteValue α U.val.1
  let g := fun i=>actualFillingHolderWriteValue α (actualFillingLocalHolderFirst (A.core p) α i U.val)
  let h := fun i j=>actualFillingHolderWriteValue α (actualFillingLocalHolderSecond (A.core p) α i j U.val)
  have agree (z : SpaceModel) (Z : z∈A.core p) : f z=f₀ z := by
    have R := (actualFilling_holder_domain_same_physical_reads A α x₀ u).2 p ⟨z,Z⟩
    change f z=actualFillingHolderWriteValue α U.val.1 z
    rw [actualFillingHolderWriteValue,dite_eq_left Z]
    exact R
  have rg (i : Ix3) (z : SpaceModel) (Z : z∈interior (A.core p)) :
      graphDir (endUnitAxis i) f z=g i z := by
    have E : f=ᶠ[𝓝 z] f₀ :=
      (isOpen_interior.eventually_mem Z).mono (fun t ht=>agree t (interior_subset ht))
    have D := (actualFilling_closed_holder_chart_full_differentials α α₀ U z Z).1
    change (fderiv ℝ f z) (endUnitAxis i)=g i z
    rw [E.fderiv_eq,D.fderiv]
    exact actualFilling_closed_jet_assembled_axis_evaluation _ _ _
  refine ⟨fun i=>?_,fun i j=>?_⟩
  · simpa only [g,actualFillingHolderWriteValue,dite_eq_left (interior_subset Y)] using rg i y Y
  · have E : graphDir (endUnitAxis j) f=ᶠ[𝓝 y] g j :=
      (isOpen_interior.eventually_mem Y).mono (fun t tY=>rg j t tY)
    have D := (actualFilling_closed_holder_chart_full_differentials α α₀ U y Y).2 j
    change (fderiv ℝ (graphDir (endUnitAxis j) f) y) (endUnitAxis i)=_
    rw [E.fderiv_eq,D.fderiv,actualFilling_closed_jet_assembled_axis_evaluation]
    simp only [actualFillingHolderWriteValue,dite_eq_left (interior_subset Y)]
    rfl

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_true_first_second_rows_of_same_normalized_holder_chart