import TOD4_TOD5_S1_ACTUAL_A_LOCAL_TRUE_QUOTIENT_SCREEN_READS_THE_SAME_CLOSED_VISIBLE_GAP_EVEN_WITH_LARGER_CAPS

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology
noncomputable section

/-- A genuine open overlap of two transverse charts has exactly the
relative closure of the same visible base. A germ proved using the
actual open subspace then returns to the original short base;
no total smooth or continuous extension of its local height. -/
theorem actualS1_original_open_transverse_overlap_preserves_and_returns_the_same_closed_visible_germ
    {Y : Type*} [TopologicalSpace Y] (W : Set Y) (Wo : IsOpen W)
    (D : Set Y) (x : W) (P : Y→Prop) :
    (∀ᶠ y in 𝓝 x,y∈closure ((Subtype.val : W→Y) ⁻¹' D)→P y.val) ↔
    ∀ᶠ y in 𝓝 x.val,y∈closure D→P y := by
  have eq (y : W) :
      y.val∈closure D↔y∈closure ((Subtype.val : W→Y) ⁻¹' D) :=
    actualS1_open_true_transverse_chart_reads_the_actual_relative_visible_closure
      Subtype.val Wo.isOpenEmbedding_subtypeVal D y
  constructor
  · intro hl
    have WN : ∀ᶠ y in 𝓝 x.val,y∈W := Wo.eventually_mem x.property
    change {y : W | y∈closure ((Subtype.val : W→Y) ⁻¹' D)→P y.val}∈𝓝 x at hl
    rw [nhds_subtype_eq_comap] at hl
    obtain ⟨A,AN,HA⟩ := mem_comap.mp hl
    filter_upwards [WN,AN] with y Y YA
    intro D'
    let z : W := ⟨y,Y⟩
    exact HA (show z.val∈A from YA) ((eq z).mp D')
  · intro ambient
    have C : ∀ᶠ y : W in 𝓝 x,y.val∈closure D→P y.val :=
      continuous_subtype_val.continuousAt.tendsto.eventually ambient
    exact C.mono fun y H Y=>H ((eq y).mpr Y)

/-- A local closed height has precisely the required continuity
when both charts are restricted to their actual common open
transverse overlap, not its artificial ambient frontier. -/
theorem actualS1_same_native_weak_height_is_continuous_on_the_visible_closure_of_every_actual_open_overlap
    {Y : Type*} [TopologicalSpace Y] (D O W : Set Y) (Wo : IsOpen W) (WO : W⊆O)
    (h : Y→ℝ) (H : ContinuousOn h (closure D∩O)) :
    ContinuousOn (h∘(Subtype.val : W→Y)) (closure ((Subtype.val : W→Y) ⁻¹' D)) := by
  apply H.comp continuous_subtype_val.continuousOn
  intro y Y
  exact ⟨(actualS1_open_true_transverse_chart_reads_the_actual_relative_visible_closure
      Subtype.val Wo.isOpenEmbedding_subtypeVal D y).mpr Y,WO y.property⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_original_open_transverse_overlap_preserves_and_returns_the_same_closed_visible_germ
#print axioms EMClassification.Tod4.actualS1_same_native_weak_height_is_continuous_on_the_visible_closure_of_every_actual_open_overlap
