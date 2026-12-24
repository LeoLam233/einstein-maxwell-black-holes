import TOD6_OTHER_END_ACTUAL_A_SINGLE_TRUE_LOCAL_AUXILIARY_TIMELIKE_LINE_APPROACHES_EVERY_SPACETIME_EVENT_FROM_BOTH_CHRONOLOGICAL_SIDES_R2
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


/-- The points found need not belong to any globally chosen auxiliary end. -/
theorem ClassificationInput.other_end_actual_every_neighbor_meets_both_true_chronological_sides_of_its_center
    (H : ClassificationInput (M:=M) (S:=S)) (p:M) (U:Set M) (hU:U∈𝓝 p) :
    (∃ z∈U, Chronological H.g H.timeDirection z p) ∧ (∃ z∈U, Chronological H.g H.timeDirection p z) := by
  obtain ⟨c,hc,hc0,r,hr,h⟩ := H.other_end_actual_every_original_event_has_one_local_two_sided_chronological_straight_line p
  have hpre : c ⁻¹' U∈𝓝 (0:ℝ) := hc.preimage_mem_nhds (hc0.symm ▸ hU)
  obtain ⟨d,hd,hin⟩ := Metric.mem_nhds_iff.mp hpre
  let s := min (r/2) (d/2)
  have hs : 0<s := lt_min (half_pos hr) (half_pos hd)
  have hsd : s<d := (min_le_right _ _).trans_lt (half_lt_self hd)
  have hsr : s≤r := (min_le_left _ _).trans (half_le_self hr.le)
  have h1 : -s∈ball (0:ℝ) d := by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_neg,abs_of_pos hs] using hsd
  have h2 : s∈ball (0:ℝ) d := by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hs] using hsd
  exact ⟨⟨_,hin h1,(h s ⟨hs,hsr⟩).1⟩,⟨_,hin h2,(h s ⟨hs,hsr⟩).2⟩⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_every_neighbor_meets_both_true_chronological_sides_of_its_center
