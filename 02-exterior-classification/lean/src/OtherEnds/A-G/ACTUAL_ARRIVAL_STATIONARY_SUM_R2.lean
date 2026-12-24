import TOD6_OTHER_END_ACTUAL_DOUBLE_ARRIVAL_COMPACT
import DOC_ORIGINAL_STATIONARY_CHRONOLOGY
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput

theorem other_end_actual_arrival_time_shifts_and_sum_is_stationary
    (H : ClassificationInput (M:=M) (S:=S))
    (x : SpaceModel) (hx : H.R < ‖x‖) (B : Set H.outside) (hB : IsCompact B)
    (hne : B.Nonempty) (hTail : ∀ q ∈ B, q.val ∈ endTail H.selectedEnd.ι H.R)
    (s : ℝ) (p : H.outside) :
    let a := H.otherEndActualForwardArrival B
    let b := H.otherEndActualBackwardArrival B
    let φ := stationaryRestriction H.flow H.outside H.outside_stationary
    a (φ s p) = a p + s ∧ b (φ s p) = b p-s ∧
      a (φ s p) + b (φ s p) = a p+b p := by
  dsimp only
  let a := H.otherEndActualForwardArrival B
  let b := H.otherEndActualBackwardArrival B
  let φ := stationaryRestriction H.flow H.outside H.outside_stationary
  have hA := (H.other_end_actual_forward_arrival_continuous_and_attained x hx B hB hne hTail).2
  have hB' := (H.other_end_actual_backward_arrival_continuous_and_attained x hx B hB hne hTail).2
  have hShiftA (t : ℝ) : a (φ s p) < t ↔ a p + s < t := by
    have hh : a p + s < t ↔ a p < t-s := by constructor <;> intro hh <;> linarith
    rw [hh]
    rw [(hA t (φ s p)).1,(hA (t-s) p).1]
    constructor
    · rintro ⟨q,hq,h⟩
      refine ⟨q,hq,?_⟩
      have hh := H.stationary_chronological (-s) h
      change Chronological H.g H.timeDirection (H.flow.eval (-s) (H.flow.eval s p.val))
        (H.flow.eval (-s) (H.flow.eval t q.val)) at hh
      rwa [←H.flow.add,neg_add_cancel,H.flow.zero,←H.flow.add,show -s+t=t-s by ring] at hh
    · rintro ⟨q,hq,h⟩
      refine ⟨q,hq,?_⟩
      have hh := H.stationary_chronological s h
      rwa [←H.flow.add,show s + (t-s) = t by ring] at hh
  have hShiftB (t : ℝ) : b (φ s p) < t ↔ b p - s < t := by
    rw [sub_lt_iff_lt_add]
    rw [(hB' t (φ s p)).1,(hB' (t+s) p).1]
    constructor
    · rintro ⟨q,hq,h⟩
      refine ⟨q,hq,?_⟩
      have hh := H.stationary_chronological (-s) h
      change Chronological H.g H.timeDirection (H.flow.eval (-s) (H.flow.eval (-t) q.val))
        (H.flow.eval (-s) (H.flow.eval s p.val)) at hh
      rwa [←H.flow.add,show -s + -t = -(t+s) by ring,←H.flow.add,neg_add_cancel,H.flow.zero] at hh
    · rintro ⟨q,hq,h⟩
      refine ⟨q,hq,?_⟩
      have hh := H.stationary_chronological s h
      rwa [←H.flow.add,show s + -(t+s) = -t by ring] at hh
  have ha : a (φ s p) = a p+s := by
    apply le_antisymm
    · exact le_of_not_gt (fun h => (lt_irrefl _) ((hShiftA _).mpr h))
    · exact le_of_not_gt (fun h => (lt_irrefl _) ((hShiftA _).mp h))
  have hb : b (φ s p) = b p-s := by
    apply le_antisymm
    · exact le_of_not_gt (fun h => (lt_irrefl _) ((hShiftB _).mpr h))
    · exact le_of_not_gt (fun h => (lt_irrefl _) ((hShiftB _).mp h))
  change a (φ s p) = a p + s ∧ b (φ s p) = b p-s ∧ a (φ s p)+b (φ s p) = a p+b p
  exact ⟨ha,hb,by rw [ha,hb]; ring⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_arrival_time_shifts_and_sum_is_stationary

