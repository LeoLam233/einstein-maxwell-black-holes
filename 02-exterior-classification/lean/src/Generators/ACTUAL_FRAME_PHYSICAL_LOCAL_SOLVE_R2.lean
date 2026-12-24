import TOD6_HORIZON_GENERATOR_ACTUAL_ALL_REAL_FRAME_PHYSICAL_READER_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_LINEAR_INTERVAL_BACK

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section

/-- Actual written linear evolution can be started with any physical
vector at either end of a true chart segment. The all-chart law is
consumed as its previously proved local covariance, not a second ODE. -/
theorem original_horizon_frame_local_both_directions_from_one_reader
    {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
    [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
    (β : ℝ → M) (hβ : Continuous β)
    (A : M → ℝ → SpaceTimeModel →L[ℝ] SpaceTimeModel)
    (p : M) (a b : ℝ) (hab : a < b)
    (hChart : ∀ s ∈ Icc a b, β s ∈ (extChartAt STModel p).source)
    (hA : ContinuousOn (A p) (Icc a b))
    (hCov : ∀ (c : ℝ → SpaceTimeModel) s, β s ∈ (extChartAt STModel p).source →
      HasDerivAt (fun t => chartForward p (β t) (c t))
        (A p s (chartForward p (β s) (c s))) s →
      HorizonFrameAt (fun j => β ⁻¹' (extChartAt STModel j).source)
        (originalHorizonFrameReader β) (fun j r v => A j r v) c s) :
    (∀ u : SpaceTimeModel, ∃ v, HorizonFrameSegment
      (fun j => β ⁻¹' (extChartAt STModel j).source) (originalHorizonFrameReader β)
      (fun j r w => A j r w) a b u v) ∧
    (∀ v : SpaceTimeModel, ∃ u, HorizonFrameSegment
      (fun j => β ⁻¹' (extChartAt STModel j).source) (originalHorizonFrameReader β)
      (fun j r w => A j r w) a b u v) := by
  have hConstruct (w : ℝ → SpaceTimeModel)
      (hw : ∀ s ∈ Icc a b, HasDerivAt w (A p s (w s)) s)
      (hGerm : ∀ s ∈ Icc a b, ∀ᶠ t in 𝓝 s,
        β t ∈ (extChartAt STModel p).source) :
      let c := fun s => chartBackward p (β s) (w s)
      ∀ s ∈ Icc a b, HorizonFrameAt
        (fun j => β ⁻¹' (extChartAt STModel j).source) (originalHorizonFrameReader β)
        (fun j r v => A j r v) c s := by
    dsimp only
    intro s hs
    have he := chartForward_backward p (β s) (hChart s hs) (w s)
    apply hCov _ s (hChart s hs)
    rw [he]
    apply (hw s hs).congr_of_eventuallyEq
    filter_upwards [hGerm s hs] with t ht
    exact chartForward_backward p (β t) ht (w t)
  -- An endpoint germ is needed by the ambient derivative, not just
  -- its interval-restricted expression.
  have hGerm (hβ : Continuous β) (s : ℝ) (hs : s ∈ Icc a b) :
      ∀ᶠ t in 𝓝 s, β t ∈ (extChartAt STModel p).source :=
    hβ.continuousAt.eventually ((isOpen_extChartAt_source p).eventually_mem (hChart s hs))
  constructor
  · intro u
    obtain ⟨w,hw₀,hw⟩ := horizon_generator_linear_frame_on_interval a b hab (A p) hA
      (chartForward p (β a) u)
    let c := fun s => chartBackward p (β s) (w s)
    refine ⟨c b,c,?_,rfl,hConstruct w hw (hGerm hβ)⟩
    change chartBackward p (β a) (w a) = u
    rw [hw₀]
    exact chartBackward_forward p (β a) (hChart a (left_mem_Icc.mpr hab.le)) u
  · intro v
    obtain ⟨w,hw₀,hw⟩ := horizon_generator_linear_frame_on_interval_from_right a b hab (A p) hA
      (chartForward p (β b) v)
    let c := fun s => chartBackward p (β s) (w s)
    refine ⟨c a,c,rfl,?_,hConstruct w hw (hGerm hβ)⟩
    change chartBackward p (β b) (w b) = v
    rw [hw₀]
    exact chartBackward_forward p (β b) (hChart b (right_mem_Icc.mpr hab.le)) v

end
end EMClassification
#print axioms EMClassification.original_horizon_frame_local_both_directions_from_one_reader