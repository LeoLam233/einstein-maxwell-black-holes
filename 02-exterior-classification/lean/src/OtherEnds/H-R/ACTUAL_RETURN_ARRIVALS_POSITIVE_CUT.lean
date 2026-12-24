import TOD6_OTHER_END_ACTUAL_DOUBLE_ARRIVAL_COMPACT
import DOC_ACTUAL_CUT_NO_CHRONOLOGY
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput

/-- Both attaining times are strictly positive on the original cut
off the source sphere, by actual cut acausality at t=0. -/
theorem other_end_return_arrivals_positive_on_original_cut_off_source_sphere
    (H : ClassificationInput (M:=M) (S:=S))
    (x : SpaceModel) (hx : H.R < ‖x‖) (B : Set H.outside) (hB : IsCompact B)
    (hne : B.Nonempty) (hTail : ∀ q ∈ B, q.val ∈ endTail H.selectedEnd.ι H.R)
    (hCut : B ⊆ H.cutInExterior)
    (p : H.outside) (hp : p ∈ H.cutInExterior) (hpB : p ∉ B) :
    0 < H.otherEndActualForwardArrival B p ∧ 0 < H.otherEndActualBackwardArrival B p := by
  have hA := (H.other_end_actual_forward_arrival_continuous_and_attained x hx B hB hne hTail).2
  have hB' := (H.other_end_actual_backward_arrival_continuous_and_attained x hx B hB hne hTail).2
  let φ := stationaryRestriction H.flow H.outside H.outside_stationary
  have hZero (q : H.outside) : φ 0 q = q := Subtype.ext (H.flow.zero _)
  constructor
  · by_contra! h
    obtain ⟨q,hq,hC⟩ := ((hA 0 p).2).mp h
    change CausalIn H.g H.timeDirection H.outside p (φ 0 q) at hC
    rw [hZero] at hC
    have he := H.cut.acausal p.val hp q.val (hCut hq)
      (actualRelativeCausal_to_ambient H.g H.timeDirection H.outside hC)
    exact hpB ((Subtype.ext he : p = q).symm ▸ hq)
  · by_contra! h
    obtain ⟨q,hq,hC⟩ := ((hB' 0 p).2).mp h
    change CausalIn H.g H.timeDirection H.outside (φ (-0) q) p at hC
    rw [neg_zero,hZero] at hC
    have he := H.cut.acausal q.val (hCut hq) p.val hp
      (actualRelativeCausal_to_ambient H.g H.timeDirection H.outside hC)
    exact hpB ((Subtype.ext he : q = p) ▸ hq)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_return_arrivals_positive_on_original_cut_off_source_sphere

