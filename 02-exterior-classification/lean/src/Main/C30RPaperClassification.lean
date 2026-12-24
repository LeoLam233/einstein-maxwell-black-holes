import C30RPublishedEinsteinMaxwellClassificationOnItsLiteralOriginalClosedAFCuts
import C30REndDirections

/-! The classification for the original end condition in (iii). Both
converse realizations retain the same ambient spacetime and cut. -/
namespace EMClassification
open OriginalCutEnds
open scoped Manifold ContDiff
noncomputable section
set_option autoImplicit false
universe u v

def AmbientRealization.hasAllOriginalCutEnds (A : AmbientRealization) : Prop :=
  letI := A.ambientTopology
  letI := A.cutTopology
  letI := A.ambientCharts
  letI := A.cutCharts
  letI := A.ambientManifold
  letI := A.cutManifold
  allDirectionsListed A.data

theorem AmbientRealization.all_original_ends_iff_compact_cut (A : AmbientRealization) :
    A.hasAllOriginalCutEnds ↔ A.hasLiteralC30ROriginalCompactCut := by
  let := A.ambientTopology
  let := A.cutTopology
  let := A.ambientCharts
  let := A.cutCharts
  let := A.ambientManifold
  let := A.cutManifold
  exact hypothesis_iii_iff_cofinal_core A.data

/-- Theorem 1.2 with (iii) read on the closure of the original embedded cut.
The forward assertion and both converse witnesses use the same end condition. -/
theorem c30r_exterior_classification :
    (∀ (M : Type u) (S : Type v) [TopologicalSpace M] [TopologicalSpace S]
      [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
      [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
      (H : ClassificationInput (M:=M) (S:=S)),
      allDirectionsListed H → ExteriorClassificationConclusion H) ∧
    (∀ p : KNParameters, ∃ A : AmbientRealization,
      A.hasInnerEndCount 1 ∧ A.readsKN p ∧ A.hasAllOriginalCutEnds) ∧
    (∀ k : ℕ, 2 ≤ k → ∀ P : MPCenters k, ∃ A : AmbientRealization,
      A.hasInnerEndCount k ∧ A.readsMP P ∧ A.hasAllOriginalCutEnds) := by
  have orig := actual_C30R_published_classification_on_its_literal_original_closed_AF_cuts.{u,v}
  refine ⟨?_, ?_, ?_⟩
  · intro M S topM topS chartsM chartsS mM mS H ways
    exact orig.1 M S H (closed_of_hypothesis_iii H ways)
  · intro p
    obtain ⟨A, count, reads, core⟩ := orig.2.1 p
    exact ⟨A, count, reads, A.all_original_ends_iff_compact_cut.mpr core⟩
  · intro k hk P
    obtain ⟨A, count, reads, core⟩ := orig.2.2 k hk P
    exact ⟨A, count, reads, A.all_original_ends_iff_compact_cut.mpr core⟩
end
end EMClassification
