import TOD6_HORIZON_GENERATOR_CANONICAL_TUBE_PARAMETER_COLUMNS_R2
import TOD6_OTHER_END_ACTUAL_THE_SAME_TRUE_WRITTEN_JACOBIAN_IS_THE_ACTUAL_FULL_FRECHET_DERIVATIVE_AT_ANY_IN_CHART_LAUNCH_OF_A_REAL_MARKED_GENERATOR_NOT_ONLY_AT_THE_AXIS_R2
import TOD6_OTHER_END_ACTUAL_THE_TRUE_ORBIT_PARAMETERIZATION_INHERITS_C2_AND_PHYSICAL_CHART_SOURCE_AT_EVERY_DISPLACEMENT_INSIDE_ITS_WRITTEN_MARKED_STATE_ROOM_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_TUBE_LONGITUDINAL_CLOCK_GERMS_R2
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The physical original g_ss as an actual scalar in height, screen and
incoming mark; no differentiability of the rough compact support is required. -/
def ClassificationInput.originalGSSAtMarkedTubeState (H:ClassificationInput (M:=M) (S:=S))
    (p:M) (W:(q:M)→TVec q) (u:ℝ×((ℝ×ℝ)×OriginalMarkedFrameState)) : ℝ :=
  let B:=extChartAt STModel p ∘ H.originalChartDoubleExponentialFromMarkedState p W
  let G:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) p)
  let d:OriginalGeneratorTubeParameters:=(0,(0,1))
  let J:=fderiv ℝ B u (genuineFourColumnMarkedInput (G u.2.2) d)
  chartB (coordTensor H.g p) (B u) J J

theorem ClassificationInput.other_end_actual_own_longitudinal_metric_slot_is_smooth_in_all_marked_data_at_the_true_incoming_frame
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (γ:ℝ→M) (L W:(q:M)→TVec q)
    (E:Fin 2→ℝ→SpaceTimeModel) (t:ℝ) (hs:γ t∈(extChartAt STModel p).source)
    (hW:∀ u∈(extChartAt STModel p).target,ContDiffAt ℝ ∞ (writtenTime W p) u)
    (hPair:H.g (γ t) (L (γ t)) (W (γ t))≠0) (hGram:horizonScreenGramDet (H.g (γ t)) (E 0 t) (E 1 t)≠0) :
    let Z:=writtenOriginalMarkedFrame γ L E p
    let G:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) p)
    ContDiffAt ℝ ∞ G (Z t) → ContDiffAt ℝ ∞ (H.originalGSSAtMarkedTubeState p W) (0,(0,Z t)) := by
  dsimp only
  intro hG
  let e:=extChartAt STModel p
  let Y:=H.originalChartDoubleExponentialFromMarkedState p W
  let B:=e ∘ Y
  let Z:=writtenOriginalMarkedFrame γ L E p
  let G:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) p)
  let q:ℝ×((ℝ×ℝ)×OriginalMarkedFrameState):=(0,(0,Z t))
  let d:OriginalGeneratorTubeParameters:=(0,(0,1))
  let J:=fun u:ℝ×((ℝ×ℝ)×OriginalMarkedFrameState) => fderiv ℝ B u (genuineFourColumnMarkedInput (G u.2.2) d)
  obtain ⟨hr,hB⟩:=H.other_end_actual_genuine_frame_input_gives_the_original_written_double_exponential_and_source_germ_without_chart_normalization_hypotheses p γ L W E t hs hW hPair hGram
  have hSub:interior (Y ⁻¹' e.source)⊆Y ⁻¹' e.source:=interior_subset
  have hY:Y q∈e.source:=hSub hr
  have h₁:=actual_four_column_written_jet_depends_smoothly_even_on_the_test_direction B G q d hB hG
  have hJ:ContDiffAt ℝ ∞ J q:=h₁.comp (f:=fun u:ℝ×((ℝ×ℝ)×OriginalMarkedFrameState) => (u,d)) q
    (contDiffAt_id.prodMk contDiffAt_const)
  have hM₀:ContDiffAt ℝ ∞ (chartB (coordTensor H.g p)) (B q):=
    (actualChartB_smooth H.g H.g_smooth p).contDiffAt ((isOpen_extChartAt_target p).mem_nhds (e.map_source hY))
  have hB₀:ContDiffAt ℝ ∞ B q:=hB
  have hM:ContDiffAt ℝ ∞ (fun u => chartB (coordTensor H.g p) (B u)) q:=
    hM₀.comp (f:=B) q hB₀
  exact (hM.clm_apply hJ).clm_apply hJ

theorem ClassificationInput.other_end_actual_marked_state_GSS_equals_the_genuine_pulled_back_longitudinal_component_at_every_own_launch
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (γ:ℝ→M) (hγ:Continuous γ)
    (L W:(q:M)→TVec q) (E:Fin 2→ℝ→SpaceTimeModel) (q:OriginalGeneratorTubeParameters)
    (hs:γ q.2.2∈(extChartAt STModel p).source) :
    let e:=extChartAt STModel p
    let Z:=writtenOriginalMarkedFrame γ L E p
    let G:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector (fun t:M => -(H.g t (W t))) p)
    let B:=e ∘ H.originalChartDoubleExponentialFromMarkedState p W
    let Ψ:=H.originalMarkedOrbitTube γ L W E
    let I:=(q.1,(q.2.1,Z q.2.2))
    let d:OriginalGeneratorTubeParameters:=(0,(0,1))
    HasDerivAt Z (G (Z q.2.2)) q.2.2 → DifferentiableAt ℝ B I →
      H.originalGSSAtMarkedTubeState p W I=immersionMetric (coordTensor H.g p) (e ∘ Ψ) q d d := by
  dsimp only
  intro hZ hB
  let e:=extChartAt STModel p
  let B:=e ∘ H.originalChartDoubleExponentialFromMarkedState p W
  let Z:=writtenOriginalMarkedFrame γ L E p
  let I:=(q.1,(q.2.1,Z q.2.2))
  let Ψ:=H.originalMarkedOrbitTube γ L W E
  let G:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector (fun t:M => -(H.g t (W t))) p)
  let d:OriginalGeneratorTubeParameters:=(0,(0,1))
  let J:=fderiv ℝ B I (genuineFourColumnMarkedInput (G (Z q.2.2)) d)
  have hv:B I=e (Ψ q):=congrArg e (H.other_end_original_written_and_physical_marked_tubes_agree_on_every_chart_of_the_real_frame p γ L W E q.2.2 hs q.2.1 q.1)
  have hJ:=H.other_end_actual_arbitrary_displaced_marked_orbit_column_agrees_with_the_original_full_tube_differential_on_its_source p γ hγ L W E q hs hZ hB
  have hCol:fderiv ℝ (e ∘ Ψ) q d=J:=DFunLike.congr_fun hJ.fderiv d
  change chartB (coordTensor H.g p) (B I) J J=chartB (coordTensor H.g p) (e (Ψ q)) (fderiv ℝ (e ∘ Ψ) q d) (fderiv ℝ (e ∘ Ψ) q d)
  rw [hv,hCol]
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_own_longitudinal_metric_slot_is_smooth_in_all_marked_data_at_the_true_incoming_frame
#print axioms EMClassification.ClassificationInput.other_end_actual_marked_state_GSS_equals_the_genuine_pulled_back_longitudinal_component_at_every_own_launch
