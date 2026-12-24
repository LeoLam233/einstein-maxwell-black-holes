import TOD6_OTHER_END_ACTUAL_THE_RAW_SELECTED_ORIGINAL_COMPACT_PHASE_OWNS_ONE_PHYSICAL_MARKED_FAMILY_WITH_ITS_OWN_INFINITE_AFFINE_TIME_SMOOTH_ORBIT_NONAFFINITY_TRUE_CUT_BOUNDARY_AND_FULL_UNIFORM_METRIC_R2
import TOD6_OTHER_END_ACTUAL_THE_INFINITE_AFFINE_BRANCH_OF_THE_ACTUAL_SELECTED_ORIGINAL_ORDINARY_GENERATOR_IS_IMPOSSIBLE_FROM_ITS_OWN_METRIC_TRUE_CUT_GERMS_AND_TRUE_SELECTED_TUBE_BOUNDARY_R7
import TOD6_OTHER_END_ACTUAL_THE_SAME_ACTUAL_EUCLIDEAN_TERMINAL_TUBE_HAS_ITS_INJECTIVE_C2_CENTRAL_CHART_AND_ALL_THE_TRUE_INFINITY_BRANCH_SLOTS_WITH_THE_UPPER_BOUND_ON_THE_WHOLE_EUCLIDEAN_SCREEN_R6
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5600
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable [MeasurableSpace M] [BorelSpace M]

theorem ClassificationInput.other_end_actual_a_nonempty_original_compact_unit_null_phase_flow_over_the_same_selected_cut_cannot_stay_in_the_true_future_ordinary_horizon
    [T2Space M] (H:ClassificationInput (M:=M) (S:=S)) (O:(p:M)→TVec p) (D:Set M)
    (hO:∀ j:M,∀ z∈(extChartAt STModel j).target,ContDiffAt ℝ ∞ (writtenTime O j) z) (hT:∀ q∈D,H.g q (O q) (O q)<0)
    (A:Set (OriginalHorizonPhase M)) (hA:IsCompact A) (hPop:A.Nonempty) (hU:A⊆H.originalAuxUnitNullPhysicalPhase O D)
    (flow:A→ℝ→A) (hId:∀ x:A,flow x 0=x)
    (hFlow:∀ x:A,∀ s:ℝ,H.OriginalNormalizedNullAt O (fun t:ℝ => (flow x t).val.raw) s)
    (hH:∀ x:A,x.val.raw.1∈H.HplusClosed ∧ x.val.raw.1∈chronoFuture H.g H.timeDirection H.saturatedEnd)
    (x₀:H.cutInExterior) (hΛ:∀ x:A,x.val.raw.1∈OriginalExteriorSideGerm.point '' closure (H.otherEndActualSeparatedOriginalCut x₀.val)) :
    False:=by
  classical
  obtain ⟨W,L,a,f,C₀,ha,hf,hC₀,hL,hW,hC,hFib,γ,E,σ,P,hB,hRet,hSt,hDyn,hAt,hClock,hN,hσ,hRate,hDOC,hBarrier,hAll,hBuf,hFlights,hZ,hX,hMetric,hBAtlas,hInfinite,hSm,hBoundary⟩:=
    H.other_end_actual_bare_selected_compact_phase_pays_one_genuine_marked_family_with_unbounded_affine_clock_smooth_orbit_nonaffinity_selected_boundary_and_entire_metric
      O D hO hT A hA hPop hU flow hId hFlow hH x₀ hΛ
  obtain ⟨x,hx⟩:=hPop
  obtain ⟨z,_⟩:=hFib ⟨x,hx⟩
  have hMet:=H.other_end_actual_one_true_euclidean_terminal_tube_owns_its_central_chart_and_real_infinite_branch_metric_including_every_upper_screen_direction
    γ L W E σ _ hAt hBAtlas hMetric
  exact H.actual_original_selected_ordinary_infinite_affine_generator_is_impossible_from_its_own_topological_boundary_full_metric_and_genuine_spacelike_cut
    x₀ γ L W E σ _ z hMet hBoundary ((hSm z).of_le (by simp)) (hInfinite z)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_a_nonempty_original_compact_unit_null_phase_flow_over_the_same_selected_cut_cannot_stay_in_the_true_future_ordinary_horizon
