import INPUT_FOUNDATION
import STATIONARY_GENERATOR_PUSHFORWARD

open Set
open scoped Manifold ContDiff
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.horizon_actual_stationary_square_invariant
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (t : ℝ) :
    H.g (H.flow.eval t p) (H.T (H.flow.eval t p)) (H.T (H.flow.eval t p)) =
      H.g p (H.T p) (H.T p) := by
  have hd : MDifferentiableAt STModel STModel (H.flow.eval t) p :=
    (H.metric_stationary t).1.contMDiffAt.mdifferentiableAt (by simp)
  have ht := stationaryGenerator_pushforward H.flow H.T H.complete_generator t p hd
  rw [← ht]
  exact ((H.metric_stationary t).2 p (H.T p) (H.T p)).symm

theorem ClassificationInput.horizon_fixed_tail_line_exact_negative_square
    (H : ClassificationInput (M:=M) (S:=S)) (x : SpaceModel) (hx : H.R < ‖x‖) :
    let m := H.selectedEnd.ι x
    let χ := -(H.g m (H.T m) (H.T m))
    0 < χ ∧ ∀ t, H.g (H.flow.eval t m) (H.T (H.flow.eval t m)) (H.T (H.flow.eval t m)) = -χ := by
  dsimp
  refine ⟨neg_pos.mpr (H.future_tail x hx).1,?_⟩
  intro t
  rw [neg_neg]
  exact H.horizon_actual_stationary_square_invariant _ t

end EMClassification
#print axioms EMClassification.ClassificationInput.horizon_actual_stationary_square_invariant
#print axioms EMClassification.ClassificationInput.horizon_fixed_tail_line_exact_negative_square