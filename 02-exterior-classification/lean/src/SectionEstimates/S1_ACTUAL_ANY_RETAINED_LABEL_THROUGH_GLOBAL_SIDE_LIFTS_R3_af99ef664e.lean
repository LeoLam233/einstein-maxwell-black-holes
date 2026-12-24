import TOD4_TOD5_S1_ACTUAL_THE_WEAK_HEIGHT_GOES_THROUGH_ITS_SAME_ORIGINAL_LABEL_ON_EACH_TRUE_SELECTED_CUT_FIBRE

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The physical lift of each point of one positive gap is
needed only inside that interval; no global family of label
selections is involved. A retained old label with clock in the
closed interval pins this exact weak height, including in a
collapsed corner and for arbitrary old representatives of a
short class. -/
theorem ClassificationInput.actualS1_any_retained_original_label_pins_the_same_visible_weak_height_in_its_true_clock_interval
    (H : ClassificationInput (M:=M) (S:=S)) (x₀ : H.cutInExterior)
    (S₀ : ActualS1RetainedOriginalSides H x₀.val)
    (k : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (K : k∈closure (H.otherEndActualSeparatedOriginalCut x₀.val))
    (v : ℝ→M) (lo hi w a : ℝ) (W : w∈Icc lo hi) (A : a∈Icc lo hi)
    (read : v a=k.point)
    (past : ∀ t∈Ioo lo hi,t<a→Chronological H.g H.timeDirection (v t) (v a))
    (fut : ∀ t∈Ioo lo hi,a<t→Chronological H.g H.timeDirection (v a) (v t))
    (side : ∀ t∈Ioo lo hi,∃ x : H.outside,x.val=v t ∧
      (t<w→x∈S₀.past)∧(w<t→x∈S₀.future)) :
    w=a := by
  classical
  let c (t : ℝ) : H.outside := if T : t∈Ioo lo hi then Classical.choose (side t T) else x₀.val
  have C (t : ℝ) (T : t∈Ioo lo hi) : (c t).val=v t ∧
      (t<w→c t∈S₀.past)∧(w<t→c t∈S₀.future) := by
    have E : c t=Classical.choose (side t T) := dite_eq_left T
    rw [E]
    exact Classical.choose_spec (side t T)
  exact H.actualS1_same_old_label_forces_the_original_weak_height_in_its_own_real_tau_fibre x₀ S₀ k K c
    lo hi w a W A (fun t T H'=>by rw [(C t T).1,←read]; exact past t T H')
      (fun t T H'=>by rw [(C t T).1,←read]; exact fut t T H')
      (fun t T=>(C t T).2.1) (fun t T=>(C t T).2.2)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_any_retained_original_label_pins_the_same_visible_weak_height_in_its_true_clock_interval

