import TOD6_OTHER_END_ACTUAL_ALL_PAST_NULL_RAYS_FROM_A_COMPACT_REAL_OLD_EDGE_PHASE_FAMILY_HAVE_ONE_FORBIDDEN_INTERVAL_R4
import TOD6_OTHER_END_ACTUAL_EVERY_ORIGINAL_LAMBDA_LABEL_PROJECTS_TO_THE_TRUE_OLD_CUT_CLOSURE_AND_THE_REAL_DOC_FRONTIER_R2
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


/-- The central forbidden intervals in the infinite affine branch,
uniformly over the actual compact frame data above Λ. The observable
g(k,N)=1 forces the required physical time orientation; it is not an
extra independent sign or an assumed radius assigned to each ray. -/
theorem ClassificationInput.other_end_actual_true_transverse_nulls_over_a_compact_original_Lambda_family_share_a_forbidden_radius
    (H : ClassificationInput (M:=M) (S:=S)) (x₀ : H.outside) (hx₀ : x₀∈H.cutInExterior)
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (L : X→OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)) (hL : Continuous L)
    (hΛ : ∀ x, L x∈closure (H.otherEndActualSeparatedOriginalCut x₀) \ H.otherEndActualSeparatedOriginalCut x₀)
    (k N : (x : X)→TVec (L x).point)
    (hChart : ∀ x, ContinuousAt (fun y => ((extChartAt STModel (L x).point) (L y).point,
      chartForward (L x).point (L y).point (N y))) x)
    (hk : ∀ x, H.g (L x).point (k x) (k x)=0) (hF : ∀ x, H.g (L x).point (k x) (H.timeDirection (L x).point)<0)
    (hn : ∀ x, H.g (L x).point (N x) (N x)=0) (hp : ∀ x, H.g (L x).point (k x) (N x)=1) :
    ∃ ε>0, ∀ x, ∀ r∈Ioc (0:ℝ) ε,
      H.actualExpBase ((L x).point,r • N x)∉range H.cut.inclusion∩H.outside := by
  have hEdge (x : X) := H.other_end_actual_original_Lambda_label_projects_to_old_cut_closure_and_DOC_frontier
    x₀ hx₀ (L x) (hΛ x)
  exact H.other_end_actual_compact_original_old_edge_past_null_phase_family_has_one_forbidden_interval
    (fun x => (L x).point) N (OriginalExteriorSideGerm.point_continuous.comp hL) hChart
    (fun x => (hEdge x).1) (fun x => (hEdge x).2.2) hn
    (fun x => H.original_null_transverse_positive_time_pair (L x).point (k x) (N x) (hk x) (hF x) (hn x) (hp x))

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_true_transverse_nulls_over_a_compact_original_Lambda_family_share_a_forbidden_radius
