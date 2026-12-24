import TOD6_OTHER_END_ACTUAL_TRUE_PAST_NULL_TRANSVERSAL_TO_AN_ORDINARY_FUTURE_SHEET_HAS_NEGATIVE_DEFINING_DERIVATIVE_WITHOUT_A_SIGN_PREMISE_R4
import TOD6_OTHER_END_ACTUAL_EVERY_REAL_ORDINARY_HORIZON_POINT_IS_ON_THE_TRUE_DOC_FRONTIER_WITHOUT_AN_OLD_LAMBDA_PREMISE
import TOD6_OTHER_END_ACTUAL_THE_SIGNED_ORDINARY_SHEET_DEFINING_FUNCTION_VANISHES_ON_THE_ACTUAL_DOC_FRONTIER_GERM_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_COMPACT_ORDINARY_TUBE_SIDE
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


/-- No membership in the old labelled Λ is assumed for off-axis screen centers.
No prescribed exterior-side sign, no guessed signed height, and
no preassigned continuous jet are inputs. The graph comes from the
physical ordinary sheet and may change with the chosen frame. -/
theorem ClassificationInput.other_end_actual_all_past_nontangent_ordinary_horizon_rays_share_a_true_positive_DOC_side
    (H : ClassificationInput (M:=M) (S:=S))
    {X:Type*} [TopologicalSpace X] [CompactSpace X]
    (b:X→M) (hb:Continuous b)
    (ho:∀ x, (b x)∈H.HplusClosed ∧ (b x)∈chronoFuture H.g H.timeDirection H.saturatedEnd)
    (N : (x:X)→TVec (b x))
    (hRead:∀ x, ContinuousAt (fun y => chartForward (b x) (b y) (N y)) x)
    (hn:∀ x, H.g (b x) (N x) (N x)=0)
    (hp:∀ x, 0<H.g (b x) (N x) (H.timeDirection (b x)))
    (hGraph : ∀ x, ∃ V:Set M, ∃ D:H.ActualHorizonGraphBox (b x) V,
      ContDiffAt ℝ 1 (horizonActualGraphDefining D.b) 0 ∧
      fderiv ℝ (horizonActualGraphDefining D.b) 0 (D.L.symm (chartForward (b x) (b x) (N x)))≠0) :
    ∃ ε>(0:ℝ), ∀ x (s:ℝ), |s|<ε → (H.actualExpBase ((b x),s • N x)∈H.outside ↔ 0<s) := by
  have hbF (x:X) : b x∈frontier H.outside :=
    H.other_end_actual_original_visible_future_horizon_is_in_the_true_DOC_frontier_without_an_old_cut_label (b x) (ho x).1 (ho x).2
  apply H.actual_compact_ordinary_tube_uniform_exterior_side (fun q : ℝ×X => H.actualExpBase (b q.2,q.1 • N q.2))
  intro x
  obtain ⟨V,D,hD,hTr⟩ := hGraph x
  obtain ⟨Y,W,hY,hYo,hW,hWo,hReal,hR,hCent⟩ :=
    H.other_end_actual_same_moving_ordinary_horizon_phases_have_a_genuine_affine_exponential_jet b N x hb.continuousAt (hRead x) D
  refine ⟨b x,V,D,Y,W,hY,hYo,hW,hReal,hR,?_,?_,?_,?_⟩
  · have hNear : ∀ᶠ z in 𝓝 (0:SpaceTimeModel), DifferentiableAt ℝ (horizonActualGraphDefining D.b) z :=
      (hD.eventually (by decide)).mono (fun z hz => hz.differentiableAt (by decide))
    exact (hYo ▸ hY.tendsto).eventually hNear
  · have hD' : ContDiffAt ℝ ((0:WithTop ENat)+1) (horizonActualGraphDefining D.b) 0 := by simpa only [zero_add] using hD
    exact hD'.fderiv_right_succ.continuousAt
  · rw [hWo]
    exact H.other_end_actual_non_tangent_physical_past_null_phase_at_the_genuine_ordinary_future_sheet_has_negative_height_derivative
      _ (ho x).1 (ho x).2 D (N x) (hn x) (hp x) (hD.differentiableAt (by decide)) hTr
  · have hZero := (hb.continuousAt (x:=x)).tendsto.eventually
      (H.other_end_actual_true_DOC_frontier_reads_as_zero_on_every_original_ordinary_graph_near_its_center D)
    filter_upwards [hCent,hZero] with y hy hf
    rw [hy]
    exact hf (hbF y)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_all_past_nontangent_ordinary_horizon_rays_share_a_true_positive_DOC_side
