import TOD6_OTHER_END_ACTUAL_THE_GENUINE_PHYSICAL_GRADIENT_OF_EACH_ACTUAL_CORNER_GRAPH_DEFINING_HEIGHT_IS_EXACTLY_ITS_OWN_RAISED_NULL_CONORMAL_AT_THAT_SAME_GRAPH_EVENT_R4
import TOD6_OTHER_END_ACTUAL_TRUE_POINTWISE_SMOOTH_TRANSVERSE_CUT_READINGS_ON_THE_SAME_LOCAL_SECTION_JOIN_TO_FULL_SMOOTHNESS_OF_ONE_ACTUAL_HEIGHT_FUNCTION_ON_A_FIXED_OPEN_SCREEN_NEIGHBORHOOD
import TOD6_OTHER_END_ACTUAL_A_GENUINE_SMOOTH_NORMALIZED_CUT_EQUATION_OWNING_ITS_TRUE_NONZERO_VERTICAL_DERIVATIVE_GIVES_THE_EXACT_FULLY_SMOOTH_SCREEN_HEIGHT_GERM_OF_THE_SAME_PHYSICAL_SECTION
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

theorem one_uninterrupted_real_first_hit_function_for_an_actual_smooth_equation_with_nonzero_clock_row_is_genuinely_smooth_on_a_single_fixed_neighborhood_and_not_only_to_each_order_at_its_center
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p:E) (T:E→ℝ) (F:E×ℝ→ℝ) (treg:ContDiffAt ℝ 1 T p)
    (smooth:∀ᶠ a in 𝓝 (p,T p),ContDiffAt ℝ ∞ F a) (vert:fderiv ℝ F (p,T p) (0,1)≠0)
    (graph:∀ᶠ a in 𝓝 (p,T p),F a=0 ↔ a.2=T a.1):
    ∀ᶠ x in 𝓝 p,ContDiffAt ℝ ∞ T x:=by
  let S:Set (E×ℝ):={a|F a=0}
  have c1:ContDiffAt ℝ 1 F (p,T p):=smooth.self_of_nhds.of_le (by simp)
  have cd:ContinuousAt (fun a:E×ℝ=>fderiv ℝ F a (0,1)) (p,T p):=(c1.fderiv_right (m:=0) (by simp)).continuousAt.clm_apply continuousAt_const
  have nz:∀ᶠ a in 𝓝 (p,T p),fderiv ℝ F a (0,1)≠0:=cd.eventually_ne vert
  apply the_same_uninterrupted_height_of_a_genuine_local_section_is_smooth_on_a_fixed_open_angular_germ_when_every_one_of_its_actual_points_has_its_own_smooth_transverse_read S p T treg graph
  filter_upwards [smooth,nz] with a sm n
  intro atZero
  have same:∀ᶠ b in 𝓝 (a.1,a.2),b∈S↔F b=0:=Filter.Eventually.of_forall (fun _=>Iff.rfl)
  obtain ⟨g,_,regular,read⟩:=a_full_smooth_true_transverse_defining_equation_produces_the_exact_native_generator_time_as_a_smooth_germ_over_the_two_actual_screen_coordinates S a.1 a.2 F sm atZero n same
  exact ⟨g,regular,read⟩
end
end EMClassification
#print axioms EMClassification.one_uninterrupted_real_first_hit_function_for_an_actual_smooth_equation_with_nonzero_clock_row_is_genuinely_smooth_on_a_single_fixed_neighborhood_and_not_only_to_each_order_at_its_center
