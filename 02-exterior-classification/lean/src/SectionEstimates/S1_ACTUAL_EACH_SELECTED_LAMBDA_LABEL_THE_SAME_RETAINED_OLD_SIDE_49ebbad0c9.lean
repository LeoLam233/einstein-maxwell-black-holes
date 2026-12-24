import TOD4_TOD5_S1_ACTUAL_BOTH_ORDINARY_RIM_CONTACTS_PRESERVE_THE_SAME_OLD_CUT_SIDE_GERM
import TOD6_OTHER_END_ACTUAL_SEPARATED_BOUNDARY_COMPACT_FROM_TRUNCATED_R6

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- A genuinely selected old-cut label gives the correct side for
every actual timelike lower or upper cap in the original D∞.
Applying openness on a transverse product makes this the uniform
local lower/upper cap choice at an ordinary horizon point. -/
theorem ClassificationInput.actualS1_true_lower_and_upper_native_temporal_caps_read_the_same_old_sides_at_a_selected_closure_label
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.cutInExterior)
    (S₀ : ActualS1RetainedOriginalSides H a.val)
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (hl : l∈closure (H.otherEndActualSeparatedOriginalCut a.val)) :
    ∀ x : H.outside,
      (Chronological H.g H.timeDirection x.val l.point→x∈S₀.past) ∧
      (Chronological H.g H.timeDirection l.point x.val→x∈S₀.future) := by
  let L := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
  let π : L→M := OriginalExteriorSideGerm.point
  let K := closure ((Subtype.val : H.outside→M) '' H.cutComponent a.val)
  have incl : H.otherEndActualSeparatedOriginalCut a.val⊆π ⁻¹' K := by
    rintro u ⟨x,X,E⟩
    change u.point∈K
    rw [E]
    exact subset_closure ⟨x,X,rfl⟩
  have hK : l.point∈K := closure_minimal incl
    (isClosed_closure.preimage OriginalExteriorSideGerm.point_continuous) hl
  have signs (x y : H.outside) (R : Chronological H.g H.timeDirection x.val y.val) :=
    H.actualS1_finite_original_timelike_pieces_preserve_both_cut_sides a.val S₀.past S₀.future
      S₀.past_open S₀.future_open S₀.disjoint S₀.cover S₀.clocks x y R
  exact H.actualS1_original_timelike_rim_reads_closed_cut_side a.val S₀.past S₀.future
    S₀.past_cut S₀.future_cut S₀.cover (fun x y R=>(signs x y R).1)
    (fun x y R=>(signs x y R).2) l.point hK

/-- The same fixed cap heights work throughout a genuine local
screen. This is an openness assertion in the selected original
exterior itself, not a passed-in side labelling of the screen. -/
theorem ClassificationInput.actualS1_selected_closure_label_pays_a_neighborhood_of_true_lower_and_upper_old_side_caps
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.cutInExterior)
    (S₀ : ActualS1RetainedOriginalSides H a.val)
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (hl : l∈closure (H.otherEndActualSeparatedOriginalCut a.val))
    {Y : Type*} [TopologicalSpace Y] (y : Y) (b c : Y→H.outside)
    (bC : ContinuousAt b y) (cC : ContinuousAt c y) :
    (Chronological H.g H.timeDirection (b y).val l.point → ∀ᶠ z in 𝓝 y,b z∈S₀.past) ∧
    (Chronological H.g H.timeDirection l.point (c y).val → ∀ᶠ z in 𝓝 y,c z∈S₀.future) := by
  have P := H.actualS1_true_lower_and_upper_native_temporal_caps_read_the_same_old_sides_at_a_selected_closure_label a S₀ l hl
  exact ⟨fun t=>bC.tendsto.eventually (S₀.past_open.eventually_mem ((P (b y)).1 t)),
    fun t=>cC.tendsto.eventually (S₀.future_open.eventually_mem ((P (c y)).2 t))⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_true_lower_and_upper_native_temporal_caps_read_the_same_old_sides_at_a_selected_closure_label
#print axioms EMClassification.ClassificationInput.actualS1_selected_closure_label_pays_a_neighborhood_of_true_lower_and_upper_old_side_caps
