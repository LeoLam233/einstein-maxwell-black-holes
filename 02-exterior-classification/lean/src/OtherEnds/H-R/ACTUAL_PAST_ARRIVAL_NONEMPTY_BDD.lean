import TOD6_OTHER_END_ACTUAL_ARRIVAL_NONEMPTY_BDD
import Mathlib.Tactic.Ring
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.other_end_actual_past_sphere_arrivals_nonempty_bdd
    (H : ClassificationInput (M:=M) (S:=S))
    (x : SpaceModel) (hx : H.R < ‖x‖) (B : Set H.outside)
    (hB : IsCompact B) (hne : B.Nonempty) (p : H.outside) :
    let A := {t : ℝ | ∃ q ∈ B, Chronological H.g H.timeDirection (H.flow.eval (-t) q.val) p.val}
    A.Nonempty ∧ BddBelow A := by
  dsimp only
  let y := H.selectedEnd.ι x
  let γ := fun t : ℝ => H.flow.eval t y
  have hy : y ∈ endTail H.selectedEnd.ι H.R := ⟨x,hx,rfl⟩
  have line : ∀ ⦃a b : ℝ⦄, a < b → Chronological H.g H.timeDirection (γ a) (γ b) := by
    intro a b hab
    exact actualStationaryLine_chronological H.g H.timeDirection H.flow H.T
      H.complete_generator y (H.futureGeneratorOnOriginalTailOrbit hy) hab
  obtain ⟨a,b,h⟩ := H.actualFixedEndCompactBracket x hx (insert p B) (hB.insert p)
  have hP := h p (mem_insert p B)
  obtain ⟨q,hq⟩ := hne
  have hQ := h q (mem_insert_of_mem _ hq)
  constructor
  · refine ⟨b-a,q,hq,?_⟩
    have h' := H.stationary_chronological (-(b-a)) hQ.2
    rw [← H.flow.add,show -(b-a)+b = a by ring] at h'
    exact h'.trans hP.1
  · refine ⟨a-b,?_⟩
    rintro t ⟨q',hq',hc⟩
    have hBack := H.stationary_chronological (-t) (h q' (mem_insert_of_mem _ hq')).1
    rw [← H.flow.add] at hBack
    have hC : Chronological H.g H.timeDirection (γ (-t+a)) (γ b) :=
      hBack.trans (hc.trans hP.2)
    by_contra! hta
    let z : H.outside := H.originalTailStationaryLine y hy b
    have hLoop : Chronological H.g H.timeDirection z.val z.val :=
      (line (by linarith : b < -t+a)).trans hC
    exact H.outside_chronological_irrefl z hLoop

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_past_sphere_arrivals_nonempty_bdd