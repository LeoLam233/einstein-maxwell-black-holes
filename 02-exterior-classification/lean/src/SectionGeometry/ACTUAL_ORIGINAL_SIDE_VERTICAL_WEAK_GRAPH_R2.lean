import TOD4_S1_ACTUAL_OLD_CUT_GLOBAL_SIDES_KEEP_PHYSICAL_CLOCK_R2
import TOD4_S1_ACTUAL_OLD_CUT_PHYSICAL_CAUSAL_CROSSING_R3
import TOD4_S1_ACTUAL_VISIBLE_VERTICAL_NATIVE_SIDE_ORDER_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Genuine future directions in the original spacetime chart imply
the P/F side crossings along the same parameter at the actual cut.
Any strictly positive vertical physical coordinate can serve. -/
theorem ClassificationInput.actualS1_old_cut_future_crosses_same_global_open_sides
    (H : ClassificationInput (M:=M) (S:=S))
    (a : H.outside) (C P F : Set H.outside)
    (Ceq : C=H.cutComponent a)
    (localSigns : ∀ x : C,∃ I : ActualS1PhysicalCutRoom H.g H.timeDirection (range H.cut.inclusion),
        x.val.val∈I.U ∧ ∀ᶠ y in 𝓝 x.val,
        y.val∈I.U ∧ (y∈C↔I.clock y.val=0) ∧
        (y∈P↔I.clock y.val<0) ∧ (y∈F↔0<I.clock y.val))
    (e : ℝ→H.outside) (t : ℝ) (ec : ContinuousAt e t) (T : e t∈C)
    (vel : ∀ I : ActualS1PhysicalCutRoom H.g H.timeDirection (range H.cut.inclusion),
      (e t).val∈I.U→∃ v,
      HasDerivAt (fun s=>extChartAt STModel I.a (e s).val) v t ∧
      ChartCausal (coordTensor H.g I.a) (writtenTime H.timeDirection I.a)
        (extChartAt STModel I.a (e t).val) v) :
    (∀ᶠ s in 𝓝[<] t,e s∈P) ∧ (∀ᶠ s in 𝓝[>] t,e s∈F) := by
  obtain ⟨I,X,L⟩ := localSigns ⟨e t,T⟩
  obtain ⟨v,D,V⟩ := vel I X
  have original : (e t).val∈range H.cut.inclusion := by
    rw [Ceq] at T
    exact connectedComponentIn_subset H.cutInExterior a T
  let γ := fun s=>extChartAt STModel I.a (e s).val
  obtain ⟨left,right⟩ := I.same_actual_future_chart_arc_crosses_with_both_signs
    (e t).val X original γ t v rfl D V
  have A := ec.tendsto.eventually L
  refine ⟨?_,?_⟩
  · filter_upwards [A.filter_mono nhdsWithin_le_nhds,left] with s Xs Y
    exact (Xs.2.2.1).mpr Y
  · filter_upwards [A.filter_mono nhdsWithin_le_nhds,right] with s Xs Y
    exact (Xs.2.2.2).mpr Y

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_old_cut_future_crosses_same_global_open_sides