import RAY_ACTUAL_ATTAIN_AND_CROSS_R2
import TOD6_OTHER_END_ACTUAL_BACKWARD_ARRIVAL_CORE
import TOD6_OTHER_END_ACTUAL_FORWARD_ARRIVAL_CORE_R2
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Any first-leg tangent of the actual attaining incoming chain is
orthogonal to every written true sphere variation at its original time. -/
theorem other_end_actual_attaining_incoming_initial_sphere_orthogonal
    (x : SpaceModel) (hx : H.R < ‖x‖) (B : Set H.outside) (hB : IsCompact B)
    (hne : B.Nonempty) (hTail : ∀ q ∈ B, q.val ∈ endTail H.selectedEnd.ι H.R)
    (p : H.outside) {o : H.outside} {a b q : actualPathClassCover o}
    (L : H.NormalLeg o a b) (hNull : L.world = 0) (hBuf : H.coverReach o b q)
    (hq : H.coverPoint o q = p.val) {w : TVec (H.coverPoint o a)}
    {c : ℝ → actualPathClassCover o} (h : H.CoverJet o a w c)
    (hC : ∀ t, ∃ z ∈ B, H.coverPoint o (c t) =
      H.flow.eval (-(H.otherEndActualBackwardArrival B p)) z.val) :
    H.g (H.coverPoint o a) L.k0 w = 0 := by
  let s := H.otherEndActualBackwardArrival B p
  have hA := (H.other_end_actual_backward_arrival_continuous_and_attained x hx B hB hne hTail).2 s p
  have hNo (t : ℝ) (ht : H.coverStrict o (c t) b) : False := by
    have ht' := (H.actualCover_pushup o hBuf).1 _ ht
    have hh := actualCoverProjectedChronological_forget H.g H.timeDirection H.outside
      (actualPathClassProjection o) ht'
    obtain ⟨z,hz,he⟩ := hC t
    change Chronological H.g H.timeDirection (H.coverPoint o (c t)) (H.coverPoint o q) at hh
    rw [he,hq] at hh
    exact (lt_irrefl s) (hA.1.mpr ⟨z,hz,hh⟩)
  apply le_antisymm
  · exact le_of_not_gt (fun e => by
      obtain ⟨t,ht⟩ := (L.shorten_start hNull h e).exists
      exact hNo t ht)
  · exact le_of_not_gt (fun e => by
      have he : 0 < H.g (H.coverPoint o a) L.k0 (-w) := by rw [map_neg]; linarith
      obtain ⟨t,ht⟩ := (L.shorten_start hNull h.reverse he).exists
      exact hNo (-t) ht)

/-- The outgoing last leg obeys the corresponding endpoint constraint
at the same actual selected sphere and its own attaining time. -/
theorem other_end_actual_attaining_outgoing_final_sphere_orthogonal
    (x : SpaceModel) (hx : H.R < ‖x‖) (B : Set H.outside) (hB : IsCompact B)
    (hne : B.Nonempty) (hTail : ∀ q ∈ B, q.val ∈ endTail H.selectedEnd.ι H.R)
    (p : H.outside) {o : H.outside} {a b q : actualPathClassCover o}
    (L : H.NormalLeg o a b) (hNull : L.world = 0) (hBuf : H.coverReach o q a)
    (hq : H.coverPoint o q = p.val) {w : TVec (H.coverPoint o b)}
    {c : ℝ → actualPathClassCover o} (h : H.CoverJet o b w c)
    (hC : ∀ t, ∃ z ∈ B, H.coverPoint o (c t) =
      H.flow.eval (H.otherEndActualForwardArrival B p) z.val) :
    H.g (H.coverPoint o b) L.k1 w = 0 := by
  let s := H.otherEndActualForwardArrival B p
  have hA := (H.other_end_actual_forward_arrival_continuous_and_attained x hx B hB hne hTail).2 s p
  have hNo (t : ℝ) (ht : H.coverStrict o a (c t)) : False := by
    have ht' := (H.actualCover_pushup o hBuf).2 _ ht
    have hh := actualCoverProjectedChronological_forget H.g H.timeDirection H.outside
      (actualPathClassProjection o) ht'
    obtain ⟨z,hz,he⟩ := hC t
    change Chronological H.g H.timeDirection (H.coverPoint o q) (H.coverPoint o (c t)) at hh
    rw [he,hq] at hh
    exact (lt_irrefl s) (hA.1.mpr ⟨z,hz,hh⟩)
  apply le_antisymm
  · exact le_of_not_gt (fun e => by
      have he : H.g (H.coverPoint o b) L.k1 (-w) < 0 := by rw [map_neg]; linarith
      obtain ⟨t,ht⟩ := (L.shorten_end hNull h.reverse he).exists
      exact hNo (-t) ht)
  · exact le_of_not_gt (fun e => by
      obtain ⟨t,ht⟩ := (L.shorten_end hNull h e).exists
      exact hNo t ht)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_attaining_incoming_initial_sphere_orthogonal
#print axioms EMClassification.ClassificationInput.other_end_actual_attaining_outgoing_final_sphere_orthogonal