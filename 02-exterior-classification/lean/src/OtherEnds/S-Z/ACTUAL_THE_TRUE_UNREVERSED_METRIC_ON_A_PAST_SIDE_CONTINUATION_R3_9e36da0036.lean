import TOD6_OTHER_END_ACTUAL_ON_EVERY_GENUINE_ONE_SIDED_PHYSICAL_HORIZON_FLOW_ROOM_THE_ORIGINAL_SCREEN_METRIC_OF_ALL_TRANSVERSE_COLUMNS_EQUALS_ITS_TRUE_CORNER_RESTRICTION_UP_TO_AND_INCLUDING_THE_ENDPOINT_R3
import TOD6_ACTUAL_TIME_REVERSE_HORIZON_AND_RAY_REGION
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.the_real_past_ordinary_half_sheet_transports_the_original_unreversed_screen_tensor_in_all_columns_right_to_its_own_true_corner_endpoint
    {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (H:ClassificationInput (M:=M) (S:=S))
    (B:V×ℝ→M) (y:V) (r:ℝ)
    (smooth:∀t∈Icc 0 r,∀ᶠ z in 𝓝 (y,t),ContMDiffAt 𝓘(ℝ,V×ℝ) STModel ∞ B z)
    (side:∀t∈Ioo 0 r,B (y,t)∈H.Hminus ∧
      ∀ᶠ z in 𝓝 (y,t),B z∈H.HminusClosed ∧ let L:=mfderiv 𝓘(ℝ,V×ℝ) STModel B z
        H.g (B z) (L (0,1)) (L (0,1))=0):
    let g:=fun t:ℝ=>fun u v:V×ℝ=>H.g (B (y,t)) (mfderiv 𝓘(ℝ,V×ℝ) STModel B (y,t) u) (mfderiv 𝓘(ℝ,V×ℝ) STModel B (y,t) v)
    ∀t∈Icc 0 r,∀u v:V×ℝ,g t u v=g 0 u v:=by
  let H':=H.horizonTimeReverse
  have eq:H'.HplusClosed=H.HminusClosed:=H.horizonTimeReverse_future_horizon
  have src:∀t∈Ioo 0 r,B (y,t)∈H'.Hplus ∧
      ∀ᶠ z in 𝓝 (y,t),B z∈H'.HplusClosed ∧ let L:=mfderiv 𝓘(ℝ,V×ℝ) STModel B z
        H'.g (B z) (L (0,1)) (L (0,1))=0:=by
    intro t ht
    obtain ⟨ord,native⟩:=side t ht
    refine ⟨⟨eq.symm ▸ ord.1,H.horizonTimeReverse_chronoFuture.symm ▸ ord.2⟩,?_⟩
    filter_upwards [native] with z mem
    exact ⟨eq.symm ▸ mem.1,mem.2⟩
  exact H'.a_smooth_sheet_family_that_is_physically_ordinary_only_on_its_open_positive_half_carries_the_same_actual_metric_in_all_native_columns_as_at_its_real_corner_endpoint B y r smooth src
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_real_past_ordinary_half_sheet_transports_the_original_unreversed_screen_tensor_in_all_columns_right_to_its_own_true_corner_endpoint
