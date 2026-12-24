import TOD6_OTHER_END_ACTUAL_NO_NONEMPTY_RAW_ORIGINAL_COMPACT_UNIT_NULL_PHASE_FLOW_CAN_STAY_IN_THE_TRUE_ORDINARY_FUTURE_HORIZON_OVER_THE_CLOSURE_OF_ONE_AND_THE_SAME_SELECTED_LABELLED_OLD_CUT_R7
import TOD6_OTHER_END_ACTUAL_A_SINGLE_WHOLE_TRUE_NORMALIZED_NULL_ORBIT_IN_AN_ORDINARY_COMPACT_SET_KEEPS_ITS_GENUINE_MINIMAL_PHASE_FLOW_AND_EVERY_REAL_TIME_INSIDE_THE_SAME_ORIGINAL_SELECTED_SUPPORT
import TOD6_OTHER_END_ACTUAL_REVERSING_THE_REAL_TIME_ORIENTATION_PRESERVES_THE_ACTUAL_CHOSEN_OLD_CUT_LABEL_PROJECTION_AND_THE_SAME_BASE_POINT_IN_THE_REAL_SEPARATED_CLOSURE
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

variable [MeasurableSpace M] [BorelSpace M]

theorem ClassificationInput.a_full_physical_auxiliary_unit_null_orbit_cannot_remain_in_the_selected_compact_ordinary_past_branch
    [T2Space M] (H:ClassificationInput (M:=M) (S:=S)) (x₀:H.cutInExterior) (O:(q:M)→TVec q) (K W:Set M)
    (hK:IsCompact K) (hW:IsCompact W) (hV:∀ j:M,∀ v∈(extChartAt STModel j).target,ContDiffAt ℝ ∞ (writtenTime O j) v)
    (hT:∀ q∈K,H.g q (O q) (O q)<0) (hMinus:W⊆H.Hminus)
    (hΛ:W⊆OriginalExteriorSideGerm.point '' closure (H.otherEndActualSeparatedOriginalCut x₀.val))
    (c:ℝ→M×SpaceTimeModel) (hBase:∀ t:ℝ,(c t).1∈W)
    (hUnit:∀ t:ℝ,(⟨c t⟩:OriginalHorizonPhase M)∈H.originalAuxUnitNullPhysicalPhase O K)
    (hN:∀ t:ℝ,H.OriginalNormalizedNullAt O c t):False:=by
  let J:=H.horizonTimeReverse
  obtain ⟨T,hT',hbs,φ,hφ,L,hCL,hNL,hInv⟩:=H.one_true_compact_ordinary_orbit_gives_a_nonempty_invariant_unit_phase_whose_every_point_lies_in_the_same_original_base_support
    O K W hK hW hV hT c hBase hUnit hN
  let A:=(fun z:T=>originalVisibleHorizonReversePhase z.val) '' L
  obtain ⟨hA,hA₀,hS,hh,flow,hid,hd,_⟩:=H.other_end_actual_ordinary_past_minimal_component_carries_true_compact_future_unit_flow_for_the_reversed_matter_field
    O K T hT' φ hφ L hCL hNL hInv (fun u _=>hMinus (hbs u))
  obtain ⟨y,_,hSel⟩:=H.other_end_actual_time_reversal_preserves_the_projection_of_the_same_selected_separated_cut_closure_for_the_same_original_cut_point x₀
  apply J.other_end_actual_a_nonempty_original_compact_unit_null_phase_flow_over_the_same_selected_cut_cannot_stay_in_the_true_future_ordinary_horizon
    O K hV hT A hA hA₀ hS flow hid hd hh y
  intro u
  rw [hSel]
  obtain ⟨t,_,ht⟩:=u.property
  exact (congrArg (fun r:OriginalHorizonPhase M=>r.raw.1) ht) ▸ hΛ (hbs t)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.a_full_physical_auxiliary_unit_null_orbit_cannot_remain_in_the_selected_compact_ordinary_past_branch
