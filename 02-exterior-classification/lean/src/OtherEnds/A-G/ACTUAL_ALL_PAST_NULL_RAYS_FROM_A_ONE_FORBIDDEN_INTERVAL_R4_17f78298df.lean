import TOD6_OTHER_END_ACTUAL_ORIGINAL_SHORT_NULL_RAY_EXCLUSION_IN_ONE_FIXED_CHART_FOR_MOVING_OLD_EDGE_AND_DIRECTION
import TOD6_OTHER_END_ACTUAL_ONE_FIXED_ACTUAL_GEODESIC_INITIAL_VALUE_DOMAIN_GIVES_UNIFORM_RADIUS_FOR_NEARBY_PHASES_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_COMPACT_COMMON_LAUNCH_RADIUS_R2
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


/-- Uniform forbidden rays for a compact family of *physical* old-edge
points and transverse null directions. Only continuity of the genuine
local phase coordinates and the pointwise old-cut/causal conditions
are assumed. Neither Λ itself nor the whole original cut must be compact. -/
theorem ClassificationInput.other_end_actual_compact_original_old_edge_past_null_phase_family_has_one_forbidden_interval
    (H : ClassificationInput (M:=M) (S:=S)) {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (b : X→M) (N : (x : X)→TVec (b x)) (hb : Continuous b)
    (hN : ∀ x, ContinuousAt (fun y => ((extChartAt STModel (b x)) (b y),
      chartForward (b x) (b y) (N y))) x)
    (hCl : ∀ x, b x∈closure (range H.cut.inclusion)) (hOut : ∀ x, b x∉H.outside)
    (hNull : ∀ x, H.g (b x) (N x) (N x)=0)
    (hPast : ∀ x, 0<H.g (b x) (N x) (H.timeDirection (b x))) :
    ∃ ε>0, ∀ x, ∀ r∈Ioc (0:ℝ) ε,
      H.actualExpBase (b x,r • N x)∉range H.cut.inclusion∩H.outside := by
  let G : Set (ℝ×X) := {z | 0<z.1 → H.actualExpBase (b z.2,z.1 • N z.2)∉range H.cut.inclusion∩H.outside}
  have hNear (x : X) : ((0:ℝ),x)∈interior G := by
    let e := extChartAt STModel (b x)
    let o := e (b x)
    have he : b x∈e.source := mem_extChartAt_source (b x)
    obtain ⟨A⟩ := actualChartIVP_exists H.g H.g_smooth H.lorentz (b x) e.target
      (isOpen_extChartAt_target (b x)) (Subset.refl _) o (e.map_source he)
    obtain ⟨U,hU,hUx,δ,hδ,hDom⟩ := other_end_actual_one_chart_initial_value_domain_has_uniform_radial_room_around_a_moving_phase
      A.domain A.domain_open o (chartForward (b x) (b x) (N x)) A.domain_mem
    have hSrc : ∀ᶠ y in 𝓝 x, b y∈e.source := (hb.continuousAt (x:=x)).tendsto.eventually
      ((isOpen_extChartAt_source (b x)).mem_nhds he)
    have hPhase : ∀ᶠ y in 𝓝 x, (e (b y),chartForward (b x) (b y) (N y))∈U :=
      (hN x).tendsto.eventually (hU.mem_nhds hUx)
    have hPar : Tendsto (Prod.snd : ℝ×X→X) (𝓝 ((0:ℝ),x)) (𝓝 x) := continuous_snd.continuousAt.tendsto
    have hSpace : Tendsto (Prod.fst : ℝ×X→ℝ) (𝓝 ((0:ℝ),x)) (𝓝 0) := continuous_fst.continuousAt.tendsto
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hPar.eventually hSrc,hPar.eventually hPhase,hSpace.eventually (Metric.ball_mem_nhds 0 hδ)]
      with z hz hP hD
    intro hr
    apply H.other_end_actual_one_fixed_IVP_excludes_past_radial_return_from_each_moving_old_cut_edge
      (b x) A (b z.2) hz (hCl z.2) (hOut z.2) (N z.2) (hNull z.2) (hPast z.2)
      δ hδ (hDom _ hP) z.1
    have hd : |z.1|<δ := by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hD
    exact ⟨hr,(le_abs_self _).trans hd.le⟩
  obtain ⟨a,ha,h⟩ := horizon_generator_compact_frame_common_open_radius (interior G) isOpen_interior hNear
  refine ⟨a/2,half_pos ha,?_⟩
  intro x r hr
  have hnr : ‖r‖<a := by rw [Real.norm_eq_abs,abs_of_nonneg hr.1.le]; exact hr.2.trans_lt (half_lt_self ha)
  exact (show (r,x)∈G from interior_subset (h r hnr x)) hr.1

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_compact_original_old_edge_past_null_phase_family_has_one_forbidden_interval
