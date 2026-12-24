import TOD6_OTHER_END_ACTUAL_EVERY_PHYSICAL_NEIGHBORHOOD_CONTAINS_BOTH_REAL_CHRONOLOGICAL_PREDECESSORS_AND_SUCCESSORS_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_AMBIENT_PUSHUP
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


/-- The causally earlier endpoint lies in the closed past if the later
one does; the dual statement holds for the closed future. Actual
point chronology is open and both local strict witnesses come from
the original manifold, without global hyperbolicity or cut data. -/
theorem ClassificationInput.other_end_actual_causal_pushup_closes_the_original_chronological_past_and_future_of_any_set
    (H : ClassificationInput (M:=M) (S:=S)) (A:Set M) (p q:M) (h:CausalReach H.g H.timeDirection p q) :
    (q∈closure (chronoPast H.g H.timeDirection A) → p∈closure (chronoPast H.g H.timeDirection A)) ∧
    (p∈closure (chronoFuture H.g H.timeDirection A) → q∈closure (chronoFuture H.g H.timeDirection A)) := by
  have hu := actual_ambient_causal_absorbs_strict H.g H.g_smooth H.lorentz H.timeDirection
    H.direction_continuous H.timelike_direction h
  constructor
  · intro hq
    apply mem_closure_iff_nhds.mpr
    intro U hU
    obtain ⟨z,hzU,hzp⟩ := (H.other_end_actual_every_neighbor_meets_both_true_chronological_sides_of_its_center p U hU).1
    have hzq := hu.1 z hzp
    have hOpen := chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction z
    obtain ⟨w,hzw,a,ha,hwa⟩ := mem_closure_iff_nhds.mp hq {w|Chronological H.g H.timeDirection z w}
      (hOpen.mem_nhds hzq)
    exact ⟨z,hzU,a,ha,Relation.TransGen.trans hzw hwa⟩
  · intro hp
    apply mem_closure_iff_nhds.mpr
    intro U hU
    obtain ⟨z,hzU,hqz⟩ := (H.other_end_actual_every_neighbor_meets_both_true_chronological_sides_of_its_center q U hU).2
    have hpz := hu.2 z hqz
    have hOpen := chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction z
    obtain ⟨w,hwz,a,ha,haw⟩ := mem_closure_iff_nhds.mp hp {w|Chronological H.g H.timeDirection w z}
      (hOpen.mem_nhds hpz)
    exact ⟨z,hzU,a,ha,Relation.TransGen.trans haw hwz⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_causal_pushup_closes_the_original_chronological_past_and_future_of_any_set
