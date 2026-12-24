import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_ALL_REAL_FROM_CHARTS
import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_COVECTOR_WRITTEN_READ_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_AUTONOMOUS_FIELD_R3

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]

/-- The true chart reader of a frame vector along the original curve. -/
def originalHorizonFrameReader (β : ℝ → M) (p : M) (s : ℝ)
    (v : SpaceTimeModel) : SpaceTimeModel := chartForward p (β s) v

theorem original_horizon_frame_reader_injective (β : ℝ → M) (p : M) (s : ℝ)
    (hs : β s ∈ (extChartAt STModel p).source) :
    Injective (originalHorizonFrameReader β p s) := by
  intro v w h
  have hh := congrArg (chartBackward p (β s)) h
  change chartBackward p (β s) (chartForward p (β s) v) =
    chartBackward p (β s) (chartForward p (β s) w) at hh
  exact (chartBackward_forward p (β s) hs v).symm.trans
    (hh.trans (chartBackward_forward p (β s) hs w))

/-- A global original vector along a single fixed physical generator from
locally produced segments. Chart injectivity and an open chart cover
now come from the original manifold, not as additional frame inputs. -/
theorem original_horizon_frame_all_real_physical_reader
    (β : ℝ → M) (hβ : Continuous β)
    (A : M → ℝ → SpaceTimeModel →L[ℝ] SpaceTimeModel) (u : SpaceTimeModel)
    (hA : ∀ p, ContinuousOn (A p) (β ⁻¹' (extChartAt STModel p).source))
    (hLocal : ∀ t : ℝ, ∃ δ > 0, ∀ a b : ℝ, a ∈ ball t δ → b ∈ ball t δ → a ≤ b →
      (∀ v : SpaceTimeModel, ∃ w, HorizonFrameSegment
        (fun p => β ⁻¹' (extChartAt STModel p).source) (originalHorizonFrameReader β)
        (fun p r w => A p r w) a b v w) ∧
      (∀ w : SpaceTimeModel, ∃ v, HorizonFrameSegment
        (fun p => β ⁻¹' (extChartAt STModel p).source) (originalHorizonFrameReader β)
        (fun p r w => A p r w) a b v w)) :
    ∃ c : ℝ → SpaceTimeModel, c 0 = u ∧ ∀ t p, β t ∈ (extChartAt STModel p).source →
      HasDerivAt (fun s => chartForward p (β s) (c s))
        (A p t (chartForward p (β t) (c t))) t := by
  apply original_frame_all_real_from_local_both_directions
    (fun p => β ⁻¹' (extChartAt STModel p).source) (originalHorizonFrameReader β) A u
  · intro t
    refine ⟨β t, (isOpen_extChartAt_source (β t)).preimage hβ,
      mem_extChartAt_source (β t), hA _, ?_⟩
    exact fun s hs => original_horizon_frame_reader_injective β (β t) s hs
  · exact hLocal

end
end EMClassification
#print axioms EMClassification.original_horizon_frame_reader_injective
#print axioms EMClassification.original_horizon_frame_all_real_physical_reader