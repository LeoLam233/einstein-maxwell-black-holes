import TOD6_OTHER_END_ACTUAL_A_GENUINE_SMOOTH_NORMALIZED_CUT_EQUATION_OWNING_ITS_TRUE_NONZERO_VERTICAL_DERIVATIVE_GIVES_THE_EXACT_FULLY_SMOOTH_SCREEN_HEIGHT_GERM_OF_THE_SAME_PHYSICAL_SECTION
import TOD6_ACTUAL_HORIZON_BOTH_SMOOTH_PHYSICAL_RIGIDITY_FROM_ORIGINAL_INPUT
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

theorem the_same_uninterrupted_height_of_a_genuine_local_section_is_smooth_on_a_fixed_open_angular_germ_when_every_one_of_its_actual_points_has_its_own_smooth_transverse_read
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S:Set (E×ℝ)) (b:E) (h:E→ℝ) (reg:ContDiffAt ℝ 1 h b)
    (graph:∀ᶠ u in 𝓝 (b,h b),u∈S ↔ u.2=h u.1)
    (localRead:∀ᶠ q in 𝓝 (b,h b),q∈S → ∃f:E→ℝ,ContDiffAt ℝ ∞ f q.1 ∧ (∀ᶠ u in 𝓝 q,u∈S ↔ u.2=f u.1)):
    ∀ᶠ x in 𝓝 b,ContDiffAt ℝ ∞ h x:=by
  let η:=fun x:E=>(x,h x)
  have c0:ContinuousAt η b:=continuousAt_id.prodMk reg.continuousAt
  have nxt:∀ᶠ x in 𝓝 b,ContDiffAt ℝ 1 h x:=reg.eventually (by decide)
  have tg:Tendsto η (𝓝 b) (𝓝 (b,h b)):=c0.tendsto
  filter_upwards [nxt,tg.eventually graph,tg.eventually (eventually_eventually_nhds.mpr graph),tg.eventually localRead] with x rg atX ng pr
  have here:η x∈S:=atX.mpr rfl
  obtain ⟨f,sm,lf⟩:=pr here
  have tx:Tendsto η (𝓝 x) (𝓝 (η x)):=(continuousAt_id.prodMk rg.continuousAt).tendsto
  have eq:h=ᶠ[𝓝 x] f:=by
    filter_upwards [tx.eventually ng,tx.eventually lf] with y oh nh
    exact nh.mp (oh.mpr rfl)
  exact sm.congr_of_eventuallyEq eq
end
end EMClassification
#print axioms EMClassification.the_same_uninterrupted_height_of_a_genuine_local_section_is_smooth_on_a_fixed_open_angular_germ_when_every_one_of_its_actual_points_has_its_own_smooth_transverse_read
