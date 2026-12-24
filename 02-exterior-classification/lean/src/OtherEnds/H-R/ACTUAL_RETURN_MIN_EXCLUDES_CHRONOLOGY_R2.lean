import TOD6_OTHER_END_ACTUAL_ARRIVAL_STATIONARY_SUM_R2
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput

/-- A true stationary translate of the minimizing section cannot meet
the open chronological diamond of its two attaining sphere times. -/
theorem other_end_original_return_minimum_excludes_open_diamond
    (H : ClassificationInput (M:=M) (S:=S))
    (x : SpaceModel) (hx : H.R < ‖x‖) (B : Set H.outside) (hB : IsCompact B)
    (hne : B.Nonempty) (hTail : ∀ q ∈ B, q.val ∈ endTail H.selectedEnd.ι H.R)
    (K : Set H.outside) (p : H.outside)
    (hMin : ∀ q ∈ K, H.otherEndActualForwardArrival B p + H.otherEndActualBackwardArrival B p ≤
      H.otherEndActualForwardArrival B q + H.otherEndActualBackwardArrival B q)
    (q : H.outside) (hq : q ∈ K) (s : ℝ) :
    ¬ ((∃ b ∈ B, Chronological H.g H.timeDirection
        (H.flow.eval (-(H.otherEndActualBackwardArrival B p)) b.val) (H.flow.eval s q.val)) ∧
      (∃ b ∈ B, Chronological H.g H.timeDirection
        (H.flow.eval s q.val) (H.flow.eval (H.otherEndActualForwardArrival B p) b.val))) := by
  rintro ⟨hBack,hFor⟩
  let φ := stationaryRestriction H.flow H.outside H.outside_stationary
  have hA := (H.other_end_actual_forward_arrival_continuous_and_attained x hx B hB hne hTail).2
  have hB' := (H.other_end_actual_backward_arrival_continuous_and_attained x hx B hB hne hTail).2
  have ha := ((hA (H.otherEndActualForwardArrival B p) (φ s q)).1).mpr hFor
  have hb := ((hB' (H.otherEndActualBackwardArrival B p) (φ s q)).1).mpr hBack
  have hSum := add_lt_add ha hb
  rw [(H.other_end_actual_arrival_time_shifts_and_sum_is_stationary x hx B hB hne hTail s q).2.2] at hSum
  exact (not_lt_of_ge (hMin q hq)) hSum

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_original_return_minimum_excludes_open_diamond

