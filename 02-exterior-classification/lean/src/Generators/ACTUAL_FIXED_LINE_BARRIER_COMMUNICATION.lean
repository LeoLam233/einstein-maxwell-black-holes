import TOD6_HORIZON_GENERATOR_ACTUAL_FIXED_LINE_SQUARE
import DOC_ORIGINAL_ACTUAL_TAIL_R2

open Set
open scoped Manifold
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The line used as the forbidden endpoint of the finite branch has
    one exact original stationary square and communicates with each
    event in the original standard DOC in both time directions. -/
theorem ClassificationInput.horizon_actual_fixed_line_barrier_and_communication
    (H : ClassificationInput (M:=M) (S:=S))
    (x : SpaceModel) (hx : H.R < ‖x‖) :
    let ℓ := fun t => H.flow.eval t (H.selectedEnd.ι x)
    ∃ χ > (0:ℝ), (∀ t, H.g (ℓ t) (H.T (ℓ t)) (H.T (ℓ t)) = -χ) ∧
      ∀ p ∈ H.outside,
        (∃ a, Chronological H.g H.timeDirection (ℓ a) p) ∧
        ∃ b, Chronological H.g H.timeDirection p (ℓ b) := by
  let ℓ := fun t => H.flow.eval t (H.selectedEnd.ι x)
  let m := H.selectedEnd.ι x
  let χ := -(H.g m (H.T m) (H.T m))
  obtain ⟨hχ,hℓ⟩ := H.horizon_fixed_tail_line_exact_negative_square x hx
  obtain ⟨hPast,hFuture⟩ := H.chronoOriginalTail_eq_sameLine x hx
  refine ⟨χ,hχ,hℓ,?_⟩
  intro p hp
  change p ∈ chronoPast H.g H.timeDirection H.saturatedEnd ∩
    chronoFuture H.g H.timeDirection H.saturatedEnd at hp
  have hF : p ∈ chronoFuture H.g H.timeDirection (range ℓ) := hFuture ▸ hp.2
  have hP : p ∈ chronoPast H.g H.timeDirection (range ℓ) := hPast ▸ hp.1
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := hF
  obtain ⟨_,⟨b,rfl⟩,hb⟩ := hP
  exact ⟨⟨a,ha⟩,⟨b,hb⟩⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.horizon_actual_fixed_line_barrier_and_communication