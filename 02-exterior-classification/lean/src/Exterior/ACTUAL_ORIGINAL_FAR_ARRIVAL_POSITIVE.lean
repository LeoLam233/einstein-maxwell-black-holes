import DOC_ACTUAL_CUT_NO_CHRONOLOGY
import DOC_ACTUAL_TAIL_QUOTIENT_OPEN_R2
import DOC_STATIONARY_TRUE_SWEEP_R2
import DOC_STATIONARY_CLOCK_R2

open Set
open scoped Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- A projected strict connection between the actual far cut and a
true stationary translate of that cut has strictly positive time.
The acausal-cut input is consumed via the verified original cut,
not restated as a hypothesis on the endpoints. -/
theorem ClassificationInput.actualOriginalFarArrival_positive
    (H : ClassificationInput (M:=M) (S:=S)) (x y : H.FarLabel) (t : ℝ)
    (h : Chronological H.g H.timeDirection (H.selectedEnd.ι x.val)
      (H.flow.eval t (H.selectedEnd.ι y.val))) : 0 < t := by
  have hcut : ¬ Chronological H.g H.timeDirection
      (H.selectedEnd.ι x.val) (H.selectedEnd.ι y.val) := by
    have h0 := H.actualCut_noChronology (H.actualTailCut x).property (H.actualTailCut y).property
    rw [H.actualTailCut_val x,H.actualTailCut_val y] at h0
    exact h0
  by_contra! hn
  rcases lt_or_eq_of_le hn with ht | ht
  · have htail : H.selectedEnd.ι y.val ∈ endTail H.selectedEnd.ι H.R :=
      ⟨y.val,y.property,rfl⟩
    have hline := actualStationaryLine_chronological H.g H.timeDirection H.flow H.T
      H.complete_generator (H.selectedEnd.ι y.val)
      (H.futureGeneratorOnOriginalTailOrbit htail) ht
    rw [H.flow.zero] at hline
    exact hcut (h.trans hline)
  · subst t
    rw [H.flow.zero] at h
    exact hcut h

end EMClassification

#print axioms EMClassification.ClassificationInput.actualOriginalFarArrival_positive
