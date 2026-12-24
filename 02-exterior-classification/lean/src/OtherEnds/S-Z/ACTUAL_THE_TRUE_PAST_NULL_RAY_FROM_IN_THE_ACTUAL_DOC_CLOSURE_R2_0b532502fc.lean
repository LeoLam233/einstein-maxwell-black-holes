import TOD6_OTHER_END_ACTUAL_EVERY_ORIGINAL_RADIAL_EXPONENTIAL_WITH_ANY_INITIAL_PHYSICAL_VECTOR_TENDS_TO_ITS_LAUNCH_POINT_R2
import TOD6_OTHER_END_ACTUAL_EVERY_TRUE_PAST_NULL_EXPONENTIAL_LAUNCH_HAS_A_POSITIVE_INTERVAL_OF_ACTUAL_CAUSAL_RETURN_TO_ITS_CENTER
import TOD6_OTHER_END_ACTUAL_CAUSAL_PREDECESSORS_AND_SUCCESSORS_PRESERVE_THE_ACTUAL_CLOSED_PAST_AND_FUTURE_OF_EVERY_SET_R2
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


/-- A past null launch from a true ordinary future-horizon point cannot
enter the other open side of the boundary. Causal push-up first keeps
it in the closed chronological past; the same true visibility witness
keeps a neighborhood in the chronological future, giving closure D∞. -/
theorem ClassificationInput.other_end_actual_past_radial_nulls_from_the_ordinary_future_horizon_stay_in_the_true_DOC_closure
    (H : ClassificationInput (M:=M) (S:=S)) (p:M)
    (hp : p∈H.HplusClosed) (hvis : p∈chronoFuture H.g H.timeDirection H.saturatedEnd)
    (N:TVec p) (hn : H.g p N N=0) (hPast : 0<H.g p N (H.timeDirection p)) :
    ∃ ε>0, ∀ s∈Ioc (0:ℝ) ε, H.actualExpBase (p,s • N)∈closure H.outside := by
  let c := fun r:ℝ => H.actualExpBase (p,r • N)
  obtain ⟨a,ha,hap⟩ := hvis
  let F := {q : M | Chronological H.g H.timeDirection a q}
  have hF : IsOpen F := chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection
    H.direction_continuous H.timelike_direction a
  obtain ⟨r,hr,hC⟩ := H.other_end_actual_short_past_null_exponential_is_causally_before_its_true_center p N hn hPast
  have ht : Tendsto c (𝓝 0) (𝓝 p) := H.other_end_actual_canonical_exponential_along_every_physical_vector_tends_to_its_true_base p N
  obtain ⟨d,hd,hBall⟩ := Metric.mem_nhds_iff.mp (ht (hF.mem_nhds hap))
  refine ⟨min r (d/2),lt_min hr (half_pos hd),?_⟩
  intro s hs
  have hsd : s<d := (hs.2.trans (min_le_right _ _)).trans_lt (half_lt_self hd)
  have hP : c s∈closure (chronoPast H.g H.timeDirection H.saturatedEnd) :=
    (H.other_end_actual_causal_pushup_closes_the_original_chronological_past_and_future_of_any_set
      H.saturatedEnd (c s) p (hC s ⟨hs.1,hs.2.trans (min_le_left _ _)⟩)).1 hp.1
  have hcF : c s∈F := hBall (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hs.1] using hsd)
  apply mem_closure_iff_nhds.mpr
  intro U hU
  obtain ⟨y,hy,hyP⟩ := mem_closure_iff_nhds.mp hP (U∩F) (inter_mem hU (hF.mem_nhds hcF))
  exact ⟨y,hy.1,hyP,a,ha,hy.2⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_past_radial_nulls_from_the_ordinary_future_horizon_stay_in_the_true_DOC_closure
