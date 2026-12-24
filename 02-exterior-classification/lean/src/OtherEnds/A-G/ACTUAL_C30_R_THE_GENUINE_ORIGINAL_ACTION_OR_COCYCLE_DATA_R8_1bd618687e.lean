import TOD6_OTHER_END_ACTUAL_C30R_THE_GROUP_LAW_OF_THE_ACTUAL_LIFTED_ORDINARY_EDGE_STEP_COMES_FROM_THE_TRUE_ORIGINAL_STATIONARY_ACTION_AND_THE_SAME_PHYSICAL_GENERATOR_CONGRUENCE_WITHOUT_AN_INVARIANT_SECTION_R8
import TOD6_OTHER_END_ACTUAL_C30R_IN_AN_ORDINARY_HORIZON_OVERLAP_THE_TWO_ACTUAL_SELECTED_EDGE_STEPS_ALWAYS_COINCIDE_BY_THE_PHYSICAL_STATIONARY_LABEL_CONGRUENCE_AND_THE_RECEIVING_OPEN_CHART_R8
import TOD6_OTHER_END_ACTUAL_A_COMPACT_HAUSDORFF_LABEL_SURFACE_PAYS_ITS_OWN_FINITE_CLOSED_CHART_CORES_AND_GLOBALIZES_THE_LOCAL_ACTION_IN_EVERY_ORIGINAL_CHART_R2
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

theorem ClassificationInput.a_true_compact_ordinary_edge_with_its_actual_centered_finite_face_charts_pays_one_global_all_real_generator_action_and_the_exact_original_stationary_screen_reads_with_no_assumed_quotient_action_compatibility
    (H:ClassificationInput (M:=M) (S:=S)){X:Type*}[TopologicalSpace X][CompactSpace X][T2Space X]
    (q:X→M)(qc:Continuous q)(ord:∀x,q x∈H.Hplus)
    (A:(i:X)→OriginalNormalizedSmoothNullLeafRoom H (q i))(e:X→OpenPartialHomeomorph X (ℝ×ℝ))
    (cent:∀x,x∈(e x).source)(read:∀i x,x∈(e i).source→((A i).read (q x)).2.1=e i x):
    ∃P:ℝ→X→X,(∀x,P 0 x=x) ∧ (∀s t x,P (s+t) x=P s (P t x)) ∧
      (∀s x,P (-s) (P s x)=x ∧ P s (P (-s) x)=x) ∧
      (∀i,∀ᶠ w:ℝ×X in 𝓝 ((0:ℝ),i),P w.1 w.2∈(e i).source ∧
        e i (P w.1 w.2)=((A i).read (H.flow.eval w.1 (q w.2))).2.1):=by
  classical
  choose N No Np Nd paid using fun i=>(A i).one_physical_open_neighborhood_of_its_ordinary_center_pays_the_real_stationary_label_congruence_for_every_target_and_for_every_horizon_event_in_it (ord i)
  let O:=fun i:X=>(e i).source∩q⁻¹'(N i)
  have op(i:X):IsOpen (O i):=(e i).open_source.inter ((No i).preimage qc)
  have center(i:X):i∈O i:=⟨cent i,Np i⟩
  have full(x:X):∃i,x∈O i:=⟨x,center x⟩
  have onH(x:X):q x∈H.HplusClosed:=(ord x).1
  let F:=fun i:X=>(A i).actualSelectedOrdinaryStep q (e i)
  have old(i x:X)(a:x∈O i):= (A i).using_the_original_physical_stationary_translate_and_the_same_selected_ordinary_edge_chart_gives_a_jointly_continuous_native_step_and_its_exact_receiving_angular_coordinate q qc (e i) (read i) x a.1 (paid i _ a.2).1
  obtain ⟨P,z,law,inv,loc⟩:=a_compact_Hausdorff_original_label_surface_requires_only_its_pointwise_true_chart_actions_and_germ_cocycles_to_obtain_one_global_action_read_correctly_in_every_original_chart O op full F
    (fun i x h=>(old i x h).1) (fun i x h=>(old i x h).2.1)
    (fun i j x ha hb=>(A i).two_actual_local_steps_on_a_selected_ordinary_edge_coincide_as_germs_at_every_common_point_by_the_original_stationary_label_congruence (A j) q qc onH (e i) (e j) (read i) (read j) x ha.1 hb.1 (paid i _ ha.2).1 (paid j _ hb.2).1 (Nd j hb.2) ((paid i _ ha.2).2 (onH x)))
    (fun i x h=>(A i).the_actual_open_chart_step_on_the_ordinary_finite_edge_has_its_own_two_time_group_law_as_a_germ_by_transport_of_the_true_original_null_generator_equivalence q qc onH (e i) (read i) x h.1 (paid i _ h.2).1 (Nd i h.2) ((paid i _ h.2).2 (onH x)))
  refine ⟨P,z,law,inv,?_⟩
  intro i
  filter_upwards [loc i i (center i),(old i i (center i)).2.2] with w eqn r
  change P w.1 w.2=F i w at eqn
  rw [eqn]
  exact ⟨r.1,r.2.1⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.a_true_compact_ordinary_edge_with_its_actual_centered_finite_face_charts_pays_one_global_all_real_generator_action_and_the_exact_original_stationary_screen_reads_with_no_assumed_quotient_action_compatibility
