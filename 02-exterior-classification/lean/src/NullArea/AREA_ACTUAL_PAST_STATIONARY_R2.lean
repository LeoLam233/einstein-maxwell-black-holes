import NULL_AREA_ACTUAL_PAST_EXHAUSTION

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

theorem actualLimitingPast_stationary_mem_iff (t : ℝ) (p : M) :
    H.flow.eval t p ∈ chronoPast H.g H.timeDirection H.saturatedEnd ↔
      p ∈ chronoPast H.g H.timeDirection H.saturatedEnd := by
  have hmap (s : ℝ) : MapsTo (H.flow.eval s) H.saturatedEnd H.saturatedEnd := by
    rintro _ ⟨a,x,hx,rfl⟩
    rw [← H.flow.add]
    exact ⟨s+a,x,hx,rfl⟩
  have hP (s : ℝ) : MapsTo (H.flow.eval s) (chronoPast H.g H.timeDirection H.saturatedEnd)
      (chronoPast H.g H.timeDirection H.saturatedEnd) := by
    rintro _ ⟨q,hq,hpq⟩
    exact ⟨_,hmap s hq,H.stationary_chronological s hpq⟩
  refine ⟨fun h => ?_,fun h => hP t h⟩
  have hp := hP (-t) h
  rw [← H.flow.add,neg_add_cancel,H.flow.zero] at hp
  exact hp

theorem actualTimeOne_iterate (n : ℕ) (p : M) :
    (H.flow.eval 1)^[n] p = H.flow.eval (n:ℝ) p := by
  induction n with
  | zero => simp [H.flow.zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,← H.flow.add,Nat.cast_succ,add_comm]

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualLimitingPast_stationary_mem_iff
#print axioms EMClassification.ClassificationInput.actualTimeOne_iterate
