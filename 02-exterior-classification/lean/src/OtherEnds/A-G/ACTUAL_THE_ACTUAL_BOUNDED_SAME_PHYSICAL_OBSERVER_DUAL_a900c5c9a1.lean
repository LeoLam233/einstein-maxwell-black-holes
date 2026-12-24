import TOD6_OTHER_END_ACTUAL_THE_REAL_MARKED_ORBIT_IS_SMOOTH_TO_EVERY_ORDER_IN_ORIGINAL_TIME_IN_ALL_ITS_PHYSICAL_CHARTS_FROM_THE_ACTUAL_AUTONOMOUS_EQUATION_ITSELF_R2
import TOD6_OTHER_END_ACTUAL_THE_PHYSICAL_OBSERVER_NONAFFINITY_READ_FROM_THE_DIAGONAL_COVECTOR_JET_OF_ONE_COMPACT_ORIGINAL_MARKED_PHASE_SET_HAS_ONE_ABSOLUTE_BOUND_IN_ALL_GENUINE_CHARTS_R2
import TOD6_OTHER_END_ACTUAL_THE_GENUINE_SMOOTH_FUTURE_OBSERVER_GIVES_THE_SAME_SMOOTH_PHYSICAL_DUAL_COVECTOR_IN_EVERY_ACTUAL_HORIZON_FRAME_CHART_R2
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

theorem ClassificationInput.other_end_actual_same_nonaffinity_is_smooth_in_real_original_time_on_each_marked_generator_without_differentiating_the_compact_mark_space
    (H:ClassificationInput (M:=M) (S:=S)) (γ:ℝ→M) (hγ:Continuous γ) (L W:(q:M)→TVec q)
    (E:Fin 2→ℝ→SpaceTimeModel) (κ:ℝ→ℝ)
    (hW:∀ j:M,∀ z∈(extChartAt STModel j).target,ContDiffAt ℝ ∞ (writtenTime W j) z)
    (hD:∀ s:ℝ,∀ j:M,γ s∈(extChartAt STModel j).source →
      let lam:=fun q:M=>-(H.g q (W q))
      let Z:=writtenOriginalMarkedFrame γ L E j
      let G:=originalMarkedFrameField (coordTensor H.g j) (horizonFrameWrittenCovector lam j)
      HasDerivAt Z (G (Z s)) s ∧ ContDiffAt ℝ ∞ G (Z s) ∧ H.realOrdinaryKappaRead lam j (γ s) (L (γ s))=κ s):
    ContDiff ℝ ∞ κ:=by
  rw [contDiff_iff_contDiffAt]
  intro s
  let j:=γ s
  let e:=extChartAt STModel j
  let Γ:=chartGamma (coordTensor H.g j)
  let lam:=fun q:M=>-(H.g q (W q))
  let Λ:=horizonFrameWrittenCovector lam j
  let x:=fun t:ℝ => e (γ t)
  let v:=fun t:ℝ => chartForward j (γ t) (L (γ t))
  have hs:γ s∈e.source:=mem_extChartAt_source _
  have hZ:=H.other_end_actual_owned_real_generator_and_both_screen_slots_are_jointly_smooth_in_original_time_on_each_true_chart
    γ hγ L E lam j s hs (fun t ht=>⟨(hD t j ht).1,(hD t j ht).2.1⟩)
  have hx:ContDiffAt ℝ ∞ x s:=hZ.fst.fst
  have hv:ContDiffAt ℝ ∞ v s:=hZ.fst.snd
  have hlam:ContDiffAt ℝ ∞ Λ (x s):=H.other_end_actual_negative_metric_dual_of_a_genuine_smooth_observer_is_smooth_in_every_frame_chart W hW j _ (e.map_source hs)
  have hc:ContDiffAt ℝ ∞ Γ (x s):=(actualChartGamma_smooth H.g H.g_smooth H.lorentz j).contDiffAt
    ((isOpen_extChartAt_target j).mem_nhds (e.map_source hs))
  have hd:=(((hlam.fderiv_right (by simp)).comp s hx).clm_apply hv).clm_apply hv
  have hΓ:=((hc.comp s hx).clm_apply hv).clm_apply hv
  have hR:ContDiffAt ℝ ∞ (fun t=>H.realOrdinaryKappaRead lam j (γ t) (L (γ t))) s:=
    (hd.sub ((hlam.comp s hx).clm_apply hΓ)).neg
  apply hR.congr_of_eventuallyEq
  filter_upwards [hγ.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source j).mem_nhds hs)] with t ht
  exact (hD t j ht).2.2.symm
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_same_nonaffinity_is_smooth_in_real_original_time_on_each_marked_generator_without_differentiating_the_compact_mark_space
