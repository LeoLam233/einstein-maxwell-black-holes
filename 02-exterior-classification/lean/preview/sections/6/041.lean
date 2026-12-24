import TOD6_OTHER_END_ACTUAL_A_SINGLE_ORIGINAL_COMPACT_NORMALIZED_NULL_ORBIT_CANNOT_REMAIN_IN_THE_TRUE_ORDINARY_FUTURE_HORIZON_OVER_THE_SELECTED_SEPARATED_OLD_CUT_R7
import TOD6_OTHER_END_ACTUAL_A_SINGLE_ORIGINAL_COMPACT_NORMALIZED_NULL_ORBIT_CANNOT_REMAIN_IN_THE_TRUE_ORDINARY_PAST_HORIZON_OVER_THE_SAME_SELECTED_SEPARATED_OLD_CUT_AFTER_PHYSICAL_TIME_REVERSAL_R7
import TOD4_TOD5_S1_ACTUAL_ORDINARY_COMPACT_PHASE_EXCLUSIONS_CAN_USE_THE_SAME_SELECTED_LABELLED_OLD_CUT_R4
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

theorem ClassificationInput.other_end_actual_original_stationary_marked_cut_supplies_both_true_ordinary_horizon_exclusions_on_the_same_selected_label_projection
    [T2Space M] (H:ClassificationInput (M:=M) (S:=S)) (x:H.cutInExterior) (V:(p:M)→TVec p) (K:Set M)
    (hK:IsCompact K) (hV:∀ j:M,∀ u∈(extChartAt STModel j).target,ContDiffAt ℝ ∞ (writtenTime V j) u)
    (hT:∀ p∈K,H.g p (V p) (V p)<0):ActualS1SelectedTwoOrdinaryNoOrbitBranches H x V K:=by
  constructor
  · intro W hW _ hPlus hΛ c hc hu hd
    exact H.a_full_physical_auxiliary_unit_null_orbit_cannot_remain_in_the_selected_compact_ordinary_future_branch
      x V K W hK hW hV hT hPlus hΛ c hc hu hd
  · intro W hW _ hMinus hΛ c hc hu hd
    exact H.a_full_physical_auxiliary_unit_null_orbit_cannot_remain_in_the_selected_compact_ordinary_past_branch
      x V K W hK hW hV hT hMinus hΛ c hc hu hd
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_original_stationary_marked_cut_supplies_both_true_ordinary_horizon_exclusions_on_the_same_selected_label_projection
