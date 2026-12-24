import DOC_ACTUAL_FIXED_END_COMPACT_BRACKET_R2
import TOD6_OTHER_END_CAUSAL_FRONT_COMPACT_ATTAINMENT
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The actual bracket around the original stationary reference line
makes each forward chronological arrival time finite in both
directions. The proof uses the original no-loop input in D∞. -/
theorem ClassificationInput.other_end_actual_chronological_sphere_arrivals_nonempty_bdd
    (H : ClassificationInput (M:=M) (S:=S))
    (x : SpaceModel) (hx : H.R < ‖x‖) (B : Set H.outside)
    (hB : IsCompact B) (hne : B.Nonempty) (p : H.outside) :
    let A := {t : ℝ | ∃ q ∈ B, Chronological H.g H.timeDirection p.val (H.flow.eval t q.val)}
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
  · refine ⟨b-a,q,hq,hP.2.trans ?_⟩
    have h' := H.stationary_chronological (b-a) hQ.1
    rw [← H.flow.add,sub_add_cancel] at h'
    exact h'
  · refine ⟨a-b,?_⟩
    rintro t ⟨q',hq',hc⟩
    have hBack := H.stationary_chronological t (h q' (mem_insert_of_mem _ hq')).2
    rw [← H.flow.add] at hBack
    have hC : Chronological H.g H.timeDirection (γ a) (γ (t+b)) :=
      hP.1.trans (hc.trans hBack)
    by_contra! hta
    let z : H.outside := H.originalTailStationaryLine y hy a
    have hLoop : Chronological H.g H.timeDirection z.val z.val :=
      hC.trans (line (by linarith))
    exact H.outside_chronological_irrefl z hLoop

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_chronological_sphere_arrivals_nonempty_bdd