import TOD6_OTHER_END_ACTUAL_THE_SAME_ACTUAL_ALREADY_GIVEN_LOCAL_INVERSE_OF_AN_ALL_ORDERS_MAP_REGAINS_ALL_ORDERS_AT_ANY_POINT_WHERE_THE_TWO_REAL_MAPS_HAVE_MUTUAL_INVERSE_GERMS_R2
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

theorem a_fixed_open_room_of_all_orders_regularity_of_the_real_forward_chart_passes_to_its_same_inverse_on_one_fixed_open_target_room_without_intersecting_infinitely_many_order_dependent_neighborhoods
    {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a:E→F) (b:F→E) (x:F) (ar:∀ᶠ z in 𝓝 (b x),ContDiffAt ℝ ∞ a z) (br:ContDiffAt ℝ (1+1) b x)
    (left:b ∘ a=ᶠ[𝓝 (b x)] id) (right:a ∘ b=ᶠ[𝓝 x] id):
    ∀ᶠ y in 𝓝 x,ContDiffAt ℝ ∞ b y:=by
  have everyL:∀ᶠ z in 𝓝 (b x),b ∘ a=ᶠ[𝓝 z] id:=eventually_eventually_nhds.mpr left
  have everyR:∀ᶠ y in 𝓝 x,a ∘ b=ᶠ[𝓝 y] id:=eventually_eventually_nhds.mpr right
  filter_upwards [br.continuousAt.eventually ar,br.continuousAt.eventually everyL,everyR,br.eventually (by decide)] with y full l r b₂
  exact an_existing_differentiable_inverse_of_a_genuine_smooth_coordinate_map_is_itself_smooth_at_the_same_actual_point_by_uniqueness_of_the_local_inverse a b y full (b₂.differentiableAt (by decide)) l r
end
end EMClassification
#print axioms EMClassification.a_fixed_open_room_of_all_orders_regularity_of_the_real_forward_chart_passes_to_its_same_inverse_on_one_fixed_open_target_room_without_intersecting_infinitely_many_order_dependent_neighborhoods
