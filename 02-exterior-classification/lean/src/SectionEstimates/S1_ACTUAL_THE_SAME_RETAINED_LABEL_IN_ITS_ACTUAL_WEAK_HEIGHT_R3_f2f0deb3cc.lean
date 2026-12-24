import TOD4_TOD5_S1_ACTUAL_EVERY_RETAINED_ORIGINAL_LABEL_PAYS_ITS_OWN_COPIED_EXTERIOR_CLOSURE_AND_CLOSED_VISIBLE_TIME_FIBRE_R2
import TOD4_TOD5_S1_ACTUAL_ANY_RETAINED_LABEL_THROUGH_A_REAL_WEAK_RECTANGLE_PINS_ITS_HEIGHT_WITHOUT_CHOOSING_GLOBAL_SIDE_LIFTS_R3
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_PHYSICAL_PRODUCT_AT_ANY_NATIVE_CLOCK_RESTARTS_THE_SAME_ORIGINAL_LARGE_TUBE

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 2250000 in
/-- Any receiving genuine local visible rectangle reads a
retained original old-cut label at its own actual clock.
The proof uses closure in the same open copy then both
original chronological directions along one real vertical.
It works at an arbitrary overlapping retained label, not
only the originally chosen center of the product. -/
theorem ClassificationInput.actualS1_the_same_old_cut_label_in_a_receiving_true_rectangle_pays_exactly_its_own_weak_graph_height
    (H : ClassificationInput (M:=M) (S:=S)) (x₀ : H.cutInExterior)
    (S₀ : ActualS1RetainedOriginalSides H x₀.val) :
    let L := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    ∀ (K : Set L) (i : K→M) (_iC : Continuous i)
      (Q : Set M) (_Qo : IsOpen Q) (π : M→M)
      (_back : ∀ z : K,i z∈Q→π (i z)=z.val.point)
      (k : K) (_kI : k.val∈interior K) (kQ : i k∈Q)
      (_old : k.val∈closure (H.otherEndActualSeparatedOriginalCut x₀.val))
      (F : OpenPartialHomeomorph (ℝ×SpaceModel) Q)
      (J : Set ℝ) (V : Set SpaceModel) (_Jo : IsOpen J) (_Vo : IsOpen V) (_JV : J×ˢV⊆F.source)
      (lo hi : SpaceModel→ℝ) (_lC : ContinuousOn lo V) (_rC : ContinuousOn hi V)
      (y : SpaceModel) (a w : ℝ) (_Ay : y∈V) (_Aj : a∈J) (_Ac : F (a,y)=⟨i k,kQ⟩),
      let D₀ := Q∩i '' (Subtype.val ⁻¹' (interior K∩{z : L|z.point∈H.outside}))
      (∀ t∈J,∀ y∈V,(F (t,y)).val∈D₀↔lo y<t∧t<hi y) →
      w∈Icc (lo y) (hi y) →
      (∀ t∈Ioo (lo y) (hi y),t<a→
        Chronological H.g H.timeDirection (π (F (t,y)).val) (π (F (a,y)).val)) →
      (∀ t∈Ioo (lo y) (hi y),a<t→
        Chronological H.g H.timeDirection (π (F (a,y)).val) (π (F (t,y)).val)) →
      (∀ t∈Ioo (lo y) (hi y),∃ x : H.outside,x.val=π (F (t,y)).val∧
        (t<w→x∈S₀.past)∧(w<t→x∈S₀.future)) →
      w=a := by
  intro L K i iC Q Qo π back k kI kQ old F J V Jo Vo JV lo hi lC rC y a w Ay Aj Ac D₀ rect W down up signs
  have C : i k∈closure D₀ :=
    H.actualS1_every_original_retained_copy_label_is_in_the_closure_of_its_own_open_copied_exterior
      K i iC Q Qo k kI kQ
  let D : Set Q := Subtype.val ⁻¹' D₀
  have QL : F (a,y)∈closure D := by
    rw [Ac]
    apply mem_closure_iff_nhds.mpr
    intro W W₀
    rw [nhds_subtype_eq_comap] at W₀
    obtain ⟨O,O₀,WO⟩ := mem_comap.mp W₀
    obtain ⟨z,Z,D'⟩ := mem_closure_iff_nhds.mp C O O₀
    exact ⟨⟨z,D'.1⟩,WO Z,D'⟩
  have closed := actualS1_same_selected_exterior_closure_in_a_true_temporal_product_reads_its_closed_visible_interval
    F D J V Jo Vo JV lo hi lC rC rect a y Aj Ay QL
  let v (t : ℝ) := π (F (t,y)).val
  have av : v a=k.val.point := by
    change π (F (a,y)).val=k.val.point
    rw [Ac]
    exact back k kQ
  exact H.actualS1_any_retained_original_label_pins_the_same_visible_weak_height_in_its_true_clock_interval
    x₀ S₀ k.val old v (lo y) (hi y) w a W closed av down up signs

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_the_same_old_cut_label_in_a_receiving_true_rectangle_pays_exactly_its_own_weak_graph_height

