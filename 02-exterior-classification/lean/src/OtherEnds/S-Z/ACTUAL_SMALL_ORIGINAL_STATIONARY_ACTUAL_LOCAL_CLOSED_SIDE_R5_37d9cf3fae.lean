import TOD6_OTHER_END_ACTUAL_AT_ONE_SELECTED_ORIGINAL_SEPARATED_LABEL_ANY_TWO_REAL_OPEN_SIDE_REPRESENTATIVES_HAVE_IDENTICAL_CLOSURES_ON_A_SINGLE_UNRESTRICTED_SPACETIME_NEIGHBORHOOD_R2
import TOD6_OTHER_END_ACTUAL_THE_CANONICAL_LIFT_OF_ONE_FIXED_SEPARATED_PHYSICAL_WINDOW_EXTENDED_BY_ITS_OWN_ANCHOR_OUTSIDE_THE_WINDOW_IS_CONTINUOUS_AT_THAT_ANCHOR_DEFERRING_NO_OFF_SHEET_SELECTION_R2
import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_FULL_TOPOLOGY
import TOD6_HORIZON_ACTUAL_SEPARATED_PERSISTENT_WINDOW_EACH_LABEL_R2
import TOD6_HORIZON_ACTUAL_SEPARATED_PERSISTENT_WINDOW_EXACT_PROJECTION_R2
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

theorem ClassificationInput.the_small_time_true_stationary_motions_of_all_points_in_one_chosen_local_closed_exterior_side_remain_in_that_same_closed_side_near_its_actual_separated_anchor
    [MeasurableSpace M] [BorelSpace M] (H:ClassificationInput (M:=M) (S:=S))
    (l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)) (V:Set M) (vg:l.germ=𝓝[V] l.point):
    ∃R:M→OriginalExteriorSideGerm (originalExteriorSideLabels H.outside),R l.point=l ∧ ContinuousAt R l.point ∧
      (∀ᶠ x in 𝓝 l.point,x∈closure V→(R x).point=x) ∧
      ∀ᶠ b in 𝓝 (l.point,(0:ℝ)),b.1∈closure V→H.flow.eval b.2 b.1∈closure V:=by
  let p:=l.point
  let Z:=OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
  have dom:p∈closure H.outside:=original_actual_side_germ_base_point_in_exterior_closure H.outside l
  obtain ⟨A⟩:=H.original_exterior_actual_atlas_window_at_all_closure dom
  obtain ⟨U,D,W,ou,od,_,_,_,_,pU,dg,pairs⟩:=original_actual_persistent_windows_per_label_for_joint H.outside l A.U A.V A.W A.openU A.center A.pairing
  let C:=closure D∩U
  let B:=OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels H.outside) U D
  have loc:l∈B:=⟨pU,dg⟩
  have bopen:IsOpen B:=OriginalExteriorSideGerm.isOpen_side_window U D ou od
  have get(a:Z)(inB:a∈B):a.point∈closure D ∧ a.germ=𝓝[D] a.point:=by
    change a.point∈U ∧ D∈a.germ at inB
    obtain ⟨w,idD,_⟩:=pairs a.point inB.1
    rcases original_local_exterior_any_label_equals_one_of_two_actual_germs H.outside a.point w a rfl with j|j
    · simpa only [idD] using j
    · have defn:w.pos∈𝓝[w.neg] a.point:=by rw [←j.2,idD];exact inB.2
      have empty:∅∈𝓝[w.neg] a.point:=by
        rw [←Set.disjoint_iff_inter_eq_empty.mp w.disjoint_sides];exact inter_mem defn self_mem_nhdsWithin
      have : NeBot (𝓝[w.neg] a.point):=mem_closure_iff_nhdsWithin_neBot.mp j.1
      exact (Filter.empty_notMem (𝓝[w.neg] a.point) empty).elim
  have pC:p∈C:=⟨(get l loc).1,pU⟩
  have eqside:= (two_representatives_of_one_true_separated_original_exterior_label_agree_as_open_sides_and_as_closed_sides_near_its_physical_base_point l V D vg (get l loc).2).2
  obtain ⟨J,read⟩:=original_actual_persistent_branch_label_lifts_closed_window_reads_point H.outside U D W pairs
  let F:=fun a:C=>(J a).val
  have center:F ⟨p,pC⟩=l:=by
    have i:J.symm ⟨l,loc⟩=⟨p,pC⟩:=Subtype.ext (read ⟨l,loc⟩)
    have e:J ⟨p,pC⟩=⟨l,loc⟩:=by rw [←i,J.apply_symm_apply]
    exact congrArg Subtype.val e
  have cf:Continuous F:=continuous_subtype_val.comp J.continuous
  obtain ⟨R,at0,rc,untouched⟩:=extending_a_continuous_map_on_a_subset_by_its_own_marked_value_preserves_continuity_at_that_actual_mark_without_any_retraction C p pC F cf.continuousAt
  have rl:R p=l:=at0.trans center
  have inC:∀ᶠ x in 𝓝 p,x∈closure V→x∈C:=by
    filter_upwards [eqside,ou.mem_nhds pU] with q eq inU
    exact fun h=>⟨eq.mp h,inU⟩
  have project:∀ᶠ x in 𝓝 p,x∈closure V→(R x).point=x:=by
    filter_upwards [inC] with x toC
    intro w;let z:C:=⟨x,toC w⟩
    have id:(J z).val.point=x:=by simpa only [J.symm_apply_apply] using (read (J z)).symm
    rw [untouched x (toC w)];exact id
  let S:=fun b:M×ℝ=>H.actualSeparatedStationaryHomeomorph b.2 (R b.1)
  have zact:H.actualSeparatedStationaryHomeomorph 0 l=l:=(H.actualSeparatedStationaryHomeomorph 0).injective (by simpa only [zero_add] using (H.actual_separated_stationary_fixed_time_group_law 0 0 l).symm)
  have s0:S (p,0)=l:=by change H.actualSeparatedStationaryHomeomorph 0 (R p)=l;rw [rl,zact]
  have joint:=H.original_exterior_actual_separated_completion_topology.2.2.2
  have cm:ContinuousAt (fun b:M×ℝ=>(b.2,R b.1)) (p,0):=continuousAt_snd.prodMk (rc.comp continuousAt_fst)
  have sc:ContinuousAt S (p,0):=joint.continuousAt.comp cm
  have st:Tendsto S (𝓝 (p,(0:ℝ))) (𝓝 l):=by simpa only [s0] using sc.tendsto
  let phi:=fun b:M×ℝ=>H.flow.eval b.2 b.1
  have phic:Continuous phi:=H.flow_smooth.continuous.comp (continuous_snd.prodMk continuous_fst)
  have phi0:phi (p,0)=p:=H.flow.zero p
  have pt:Tendsto phi (𝓝 (p,(0:ℝ))) (𝓝 p):=by simpa only [phi0] using phic.tendsto (p,(0:ℝ))
  refine ⟨R,rl,rc,project,?_⟩
  filter_upwards [(continuous_fst.tendsto (p,(0:ℝ))).eventually project,st.eventually (bopen.mem_nhds loc),pt.eventually eqside] with b exact' good final
  intro inside
  have hit:(S b).point=phi b:=(H.actual_separated_stationary_projects_original_flow b.2 (R b.1)).trans (congrArg (H.flow.eval b.2) (exact' inside))
  exact final.mpr (hit ▸ (get (S b) good).1)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_small_time_true_stationary_motions_of_all_points_in_one_chosen_local_closed_exterior_side_remain_in_that_same_closed_side_near_its_actual_separated_anchor
