import TOD4_S1_ACTUAL_SMOOTH_PHYSICAL_FUTURE_OBSERVER_FROM_ORIGINAL_COMPACT_R3
import TOD4_S1_ACTUAL_SMOOTH_OBSERVER_ORIGINAL_FUTURE_NATIVE_ROOM

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The original compact footprint fixes one original auxiliary
observer, with the same true future sign throughout an open
neighborhood rather than only at its compact points. -/
theorem ClassificationInput.actualS1_raw_compact_physical_footprint_has_one_smooth_original_future_observer_on_an_open_room
    (H : ClassificationInput (M:=M) (S:=S)) (K : Set M) (Kc : IsCompact K) :
    ∃ (O : Set M) (V : (x : M)→TVec x),IsOpen O∧K⊆O ∧
      (∀ q z,z∈(extChartAt STModel q).target→ContDiffAt ℝ ∞ (writtenTime V q) z) ∧
      ∀ x∈O,FutureTimelike H.g H.timeDirection x (V x) := by
  classical
  obtain ⟨V,VS,VK⟩ := H.actualS1_original_compact_produces_own_smooth_future_observer K Kc
  choose U Uo center Usub cone coneV future aux pos using fun x : K=>
    H.actualS1_original_future_observer_has_open_native_common_cone_room V x.val VS (VK x.val x.property)
  let e (i : K) := extChartAt STModel i.val
  let A (i : K) := (e i).source∩e i ⁻¹' U i
  let O := ⋃ i : K,A i
  refine ⟨O,V,isOpen_iUnion (fun i=>
    (continuousOn_extChartAt i.val).isOpen_inter_preimage (isOpen_extChartAt_source i.val) (Uo i)),?_,VS,?_⟩
  · intro x X
    exact mem_iUnion.mpr ⟨⟨x,X⟩,mem_extChartAt_source _,center ⟨x,X⟩⟩
  · intro x X
    obtain ⟨i,I⟩ := mem_iUnion.mp X
    have S := future i (e i x) I.2
    rwa [(e i).left_inv I.1] at S

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_raw_compact_physical_footprint_has_one_smooth_original_future_observer_on_an_open_room
