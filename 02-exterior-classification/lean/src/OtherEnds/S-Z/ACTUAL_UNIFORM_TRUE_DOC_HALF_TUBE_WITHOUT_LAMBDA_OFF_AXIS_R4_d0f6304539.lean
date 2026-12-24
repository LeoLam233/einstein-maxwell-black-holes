import TOD6_OTHER_END_ACTUAL_A_CONTINUOUS_TRUE_HORIZON_ORBIT_THROUGH_ANY_VISIBLE_POINT_LOCALLY_LIES_ON_THE_DOC_FRONTIER
import TOD6_OTHER_END_ACTUAL_ONE_UNIFORM_PHYSICAL_POSITIVE_RADIUS_FOR_THE_WHOLE_ORDINARY_SCREEN_DISK_WITHOUT_PUTTING_OFF_AXIS_CENTERS_IN_LAMBDA_R5
import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_NULL_GENERATOR_AND_A_NONZERO_PHYSICAL_CROSS_PAIR_PAY_TRANSVERSALITY_FOR_A_TRUE_SMOOTH_ORDINARY_BOX
import TOD6_HORIZON_GENERATOR_ACTUAL_ORIGINAL_TRANSVERSE_PAST_NO_FRAME_R3
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


/-- Positivity throughout an arbitrary compact family of actual
ordinary screen centers, using the true orbit velocities and a
nonzero cross pairing, with no selected old-cut labels away from
the central axis. -/
theorem ClassificationInput.other_end_actual_native_compact_screen_orbits_pay_the_DOC_side_without_an_off_axis_old_cut_label_or_a_graph
    (H : ClassificationInput (M:=M) (S:=S)) {X:Type*} [TopologicalSpace X] [CompactSpace X]
    (b:X→M) (hb:Continuous b) (ho:∀ x, b x∈H.HplusClosed ∧ b x∈chronoFuture H.g H.timeDirection H.saturatedEnd)
    (k N : (x:X)→TVec (b x))
    (hRead:∀ x, ContinuousAt (fun y => chartForward (b x) (b y) (N y)) x)
    (hk:∀ x, H.g (b x) (k x) (k x)=0) (hF:∀ x, H.g (b x) (k x) (H.timeDirection (b x))<0)
    (hn:∀ x, H.g (b x) (N x) (N x)=0) (hC:∀ x, H.g (b x) (k x) (N x)=1)
    (γ:X→ℝ→M) (hγ:∀ x, γ x 0=b x ∧ ContinuousAt (γ x) 0 ∧ (∀ᶠ t in 𝓝 (0:ℝ), γ x t∈H.HplusClosed) ∧
      HasDerivAt (fun s => (extChartAt STModel (b x)) (γ x s)) (chartForward (b x) (b x) (k x)) 0) :
    ∃ ε>(0:ℝ), ∀ x (s:ℝ), |s|<ε → (H.actualExpBase (b x,s • N x)∈H.outside ↔ 0<s) := by
  apply H.other_end_actual_all_past_nontangent_ordinary_horizon_rays_share_a_true_positive_DOC_side
    b hb ho N hRead hn (fun x => H.original_null_transverse_positive_time_pair (b x) (k x) (N x) (hk x) (hF x) (hn x) (hC x))
  intro x
  obtain ⟨h0,hct,hH,hD⟩ := hγ x
  have hI : γ x 0∈chronoFuture H.g H.timeDirection H.saturatedEnd := h0.symm ▸ (ho x).2
  exact H.other_end_actual_physical_null_orbit_and_its_nonzero_cross_pair_supply_the_original_smooth_transverse_room
    (b x) (ho x).1 (ho x).2 (k x) (N x) (hk x) (by rw [hC x]; exact one_ne_zero) (γ x)
    h0 hct (H.other_end_actual_any_horizon_orbit_at_a_visible_ordinary_point_has_a_true_DOC_frontier_germ (γ x) 0 hct hI hH) hD

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_native_compact_screen_orbits_pay_the_DOC_side_without_an_off_axis_old_cut_label_or_a_graph
