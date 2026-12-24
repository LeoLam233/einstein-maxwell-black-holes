import TOD4_TOD5_S1_ACTUAL_ANY_RETAINED_LABEL_THROUGH_A_REAL_WEAK_RECTANGLE_PINS_ITS_HEIGHT_WITHOUT_CHOOSING_GLOBAL_SIDE_LIFTS_R3
import TOD4_TOD5_S1_ACTUAL_THE_SAME_RETAINED_LABEL_IN_EVERY_RECEIVING_TRUE_RECTANGLE_PINS_ITS_ACTUAL_WEAK_HEIGHT_R3

namespace EMClassification
open Set Filter Function Topology Tod4
open scoped Topology Manifold ContDiff
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

omit [MeasurableSpace M] [BorelSpace M] in
set_option maxHeartbeats 2000000 in
/-- The two true chronological comparisons and old sides need
only be known in the actual common short clock window. The
old point and the weak contact both lie there. Clipping the
interval for this proof does not identify the different
larger roots that are retained by different products. -/
theorem ClassificationInput.actualS1_same_original_old_label_pins_the_weak_contact_with_only_short_clock_chronology
    (H : ClassificationInput (M:=M) (S:=S)) (x₀ : H.cutInExterior)
    (S₀ : ActualS1RetainedOriginalSides H x₀.val)
    (k : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (K : k∈closure (H.otherEndActualSeparatedOriginalCut x₀.val))
    (v : ℝ→M) (lo hi j₀ j₁ w a : ℝ)
    (W : w∈Icc lo hi∩Ioo j₀ j₁) (A : a∈Icc lo hi∩Ioo j₀ j₁)
    (read : v a=k.point)
    (past : ∀ t∈Ioo lo hi∩Ioo j₀ j₁,t<a→Chronological H.g H.timeDirection (v t) (v a))
    (fut : ∀ t∈Ioo lo hi∩Ioo j₀ j₁,a<t→Chronological H.g H.timeDirection (v a) (v t))
    (side : ∀ t∈Ioo lo hi∩Ioo j₀ j₁,∃ x : H.outside,x.val=v t ∧
      (t<w→x∈S₀.past)∧(w<t→x∈S₀.future)) :
    w=a := by
  have W' : w∈Icc (max lo j₀) (min hi j₁) :=
    ⟨max_le W.1.1 W.2.1.le,le_min W.1.2 W.2.2.le⟩
  have A' : a∈Icc (max lo j₀) (min hi j₁) :=
    ⟨max_le A.1.1 A.2.1.le,le_min A.1.2 A.2.2.le⟩
  have sub : Ioo (max lo j₀) (min hi j₁)⊆Ioo lo hi∩Ioo j₀ j₁ :=
    fun _ T=>⟨⟨(le_max_left _ _).trans_lt T.1,T.2.trans_le (min_le_left _ _)⟩,
             ⟨(le_max_right _ _).trans_lt T.1,T.2.trans_le (min_le_right _ _)⟩⟩
  exact H.actualS1_any_retained_original_label_pins_the_same_visible_weak_height_in_its_true_clock_interval
    x₀ S₀ k K v (max lo j₀) (min hi j₁) w a W' A' read
    (fun t T=>past t (sub T)) (fun t T=>fut t (sub T)) (fun t T=>side t (sub T))

set_option maxHeartbeats 2350000 in
/-- Read the closed visible interval from the old label's actual
copied exterior closure, and pin the weak contact using only the
small clock buffer of that same receiving rectangle. -/
theorem ClassificationInput.actualS1_any_overlapping_retained_label_pins_the_weak_height_in_its_own_short_buffer_of_the_same_large_product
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
      (y : SpaceModel) (a w j₀ j₁ : ℝ) (_Ay : y∈V)
      (_buf : Ioo j₀ j₁⊆J) (_Aw : a∈Ioo j₀ j₁) (_Ww : w∈Ioo j₀ j₁)
      (_Ac : F (a,y)=⟨i k,kQ⟩),
      let D₀ := Q∩i '' (Subtype.val ⁻¹' (interior K∩{z : L|z.point∈H.outside}))
      (∀ t∈J,∀ y∈V,(F (t,y)).val∈D₀↔lo y<t∧t<hi y) →
      w∈Icc (lo y) (hi y) →
      (∀ t∈Ioo (lo y) (hi y)∩Ioo j₀ j₁,t<a→
        Chronological H.g H.timeDirection (π (F (t,y)).val) (π (F (a,y)).val)) →
      (∀ t∈Ioo (lo y) (hi y)∩Ioo j₀ j₁,a<t→
        Chronological H.g H.timeDirection (π (F (a,y)).val) (π (F (t,y)).val)) →
      (∀ t∈Ioo (lo y) (hi y)∩Ioo j₀ j₁,∃ x : H.outside,x.val=π (F (t,y)).val∧
        (t<w→x∈S₀.past)∧(w<t→x∈S₀.future)) →
      w=a := by
  intro L K i iC Q Qo π back k kI kQ old F J V Jo Vo JV lo hi lC rC y a w j₀ j₁ Ay buf Aw Ww Ac D₀ rect W down up signs
  have C : i k∈closure D₀ :=
    H.actualS1_every_original_retained_copy_label_is_in_the_closure_of_its_own_open_copied_exterior
      K i iC Q Qo k kI kQ
  let D : Set Q := Subtype.val ⁻¹' D₀
  have QL : F (a,y)∈closure D := by
    rw [Ac]
    apply mem_closure_iff_nhds.mpr
    intro U U₀
    rw [nhds_subtype_eq_comap] at U₀
    obtain ⟨O,O₀,UO⟩ := mem_comap.mp U₀
    obtain ⟨z,Z,D'⟩ := mem_closure_iff_nhds.mp C O O₀
    exact ⟨⟨z,D'.1⟩,UO Z,D'⟩
  have closed := actualS1_same_selected_exterior_closure_in_a_true_temporal_product_reads_its_closed_visible_interval
    F D J V Jo Vo JV lo hi lC rC rect a y (buf Aw) Ay QL
  let v (t : ℝ) := π (F (t,y)).val
  have av : v a=k.val.point := by
    change π (F (a,y)).val=k.val.point
    rw [Ac]
    exact back k kQ
  exact H.actualS1_same_original_old_label_pins_the_weak_contact_with_only_short_clock_chronology
    x₀ S₀ k.val old v (lo y) (hi y) j₀ j₁ w a ⟨W,Ww⟩ ⟨closed,Aw⟩ av down up signs

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_original_old_label_pins_the_weak_contact_with_only_short_clock_chronology
#print axioms EMClassification.ClassificationInput.actualS1_any_overlapping_retained_label_pins_the_weak_height_in_its_own_short_buffer_of_the_same_large_product
