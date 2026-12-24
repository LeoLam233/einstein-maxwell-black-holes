import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_JOINT_UNIFORM_JET_LIMIT_R2
import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_TRIPLE_PHYSICAL_PROJECTIONS

/-! Keep the exact closed chart jet after simultaneous uniform
limits at orders zero, one, and two. This is the operation
needed on the large Hölder Banach space: uniform convergence
of the slots suffices, not convergence in their Hölder norm. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace ContinuousLinearMap
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
noncomputable section

theorem actualFilling_closed_chart_jet_retains_actual_uniform_slot_limits
    {S : Set SpaceModel} (α : ℝ) (u : ℕ→ActualFillingClosedHolderJet S α)
    (f : actualGraphHolderSubmodule S α) (g : Ix3→actualGraphHolderSubmodule S α)
    (h : Ix3→Ix3→actualGraphHolderSubmodule S α)
    (L : Tendsto (fun n=>(u n).val.1.val.1) atTop (𝓝 f.val.1))
    (G : ∀ i,Tendsto (fun n=>(actualFillingLocalHolderFirst S α i (u n).val).val.1) atTop (𝓝 (g i).val.1))
    (H : ∀ i j,Tendsto (fun n=>(actualFillingLocalHolderSecond S α i j (u n).val).val.1) atTop (𝓝 (h i j).val.1)) :
    ∃ v : ActualFillingClosedHolderJet S α,
      v.val.1=f ∧
      (∀ i,actualFillingLocalHolderFirst S α i v.val=g i) ∧
      ∀ i j,actualFillingLocalHolderSecond S α i j v.val=h i j := by
  let J : ActualFillingLocalHolderJet S α :=
    (f,actualFillingHolderTripleOf g,actualFillingHolderTripleOf (fun i=>actualFillingHolderTripleOf (h i)))
  have e₁ (i : Ix3) : actualFillingLocalHolderFirst S α i J=g i := by
    change actualFillingHolderTripleProjection i (actualFillingHolderTripleOf g)=_
    exact actualFillingHolderTripleOf_projection g i
  have e₂ (i j : Ix3) : actualFillingLocalHolderSecond S α i j J=h i j := by
    change actualFillingHolderTripleProjection j
      (actualFillingHolderTripleProjection i (actualFillingHolderTripleOf (fun i=>actualFillingHolderTripleOf (h i))))=_
    rw [actualFillingHolderTripleOf_projection,actualFillingHolderTripleOf_projection]
  have first (T : ActualFillingHolderAxisSegment S) :
      J.1.val.1 (T.path T.right)-J.1.val.1 (T.path T.left)=
      ∫ t in T.left..T.right,(actualFillingLocalHolderFirst S α T.axis J).val.1 (T.path t) := by
    rw [e₁]
    exact actualFilling_uniform_chart_jet_limit_keeps_exact_axis_FTC T
      (fun n=>(u n).val.1.val.1) (fun n=>(actualFillingLocalHolderFirst S α T.axis (u n).val).val.1)
      f.val.1 (g T.axis).val.1 L (G T.axis)
      (fun n=>actualFilling_closed_holder_first_reads_exact_FTC α (u n) T)
  have second (i : Ix3) (T : ActualFillingHolderAxisSegment S) :
      (actualFillingLocalHolderFirst S α i J).val.1 (T.path T.right)-
        (actualFillingLocalHolderFirst S α i J).val.1 (T.path T.left)=
        ∫ t in T.left..T.right,(actualFillingLocalHolderSecond S α i T.axis J).val.1 (T.path t) := by
    rw [e₁,e₂]
    exact actualFilling_uniform_chart_jet_limit_keeps_exact_axis_FTC T
      (fun n=>(actualFillingLocalHolderFirst S α i (u n).val).val.1)
      (fun n=>(actualFillingLocalHolderSecond S α i T.axis (u n).val).val.1)
      (g i).val.1 (h i T.axis).val.1 (G i) (H i T.axis)
      (fun n=>actualFilling_closed_holder_second_reads_exact_FTC α (u n) i T)
  obtain ⟨v,V⟩ := actualFilling_same_holder_jets_enter_without_smooth_density α J first second
  exact ⟨v,by rw [V];exact ⟨rfl,e₁,e₂⟩⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_closed_chart_jet_retains_actual_uniform_slot_limits