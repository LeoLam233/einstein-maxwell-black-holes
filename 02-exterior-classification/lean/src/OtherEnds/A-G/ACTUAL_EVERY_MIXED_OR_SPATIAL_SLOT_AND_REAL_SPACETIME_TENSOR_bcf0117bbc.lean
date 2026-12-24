import TOD6_OTHER_END_ACTUAL_THE_TRUE_LONGITUDINAL_METRIC_SLOT_HAS_A_UNIFORM_RADIAL_SECOND_DERIVATIVE_BOUND_ON_WHOLE_SEGMENTS_IN_A_SINGLE_PHYSICAL_CHART_FOR_EACH_ROUGH_COMPACT_MARKED_ORBIT_R4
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

def ClassificationInput.originalMetricOfTwoMarkedTubeColumns (H:ClassificationInput (M:=M) (S:=S))
    (p:M) (W:(q:M)→TVec q) (v w:OriginalGeneratorTubeParameters) (u:NativeMarkedSlotState) : ℝ :=
  let B:=extChartAt STModel p ∘ H.originalChartDoubleExponentialFromMarkedState p W
  let G:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) p)
  let J:=fun d:OriginalGeneratorTubeParameters => fderiv ℝ B u (genuineFourColumnMarkedInput (G u.2.2) d)
  chartB (coordTensor H.g p) (B u) (J v) (J w)

theorem ClassificationInput.other_end_actual_any_two_true_tube_columns_have_a_smooth_marked_scalar_in_the_same_original_physical_metric
    (H:ClassificationInput (M:=M) (S:=S)) (v w:OriginalGeneratorTubeParameters) (p:M) (γ:ℝ→M) (L W:(q:M)→TVec q)
    (E:Fin 2→ℝ→SpaceTimeModel) (t:ℝ) (hs:γ t∈(extChartAt STModel p).source)
    (hW:∀ u∈(extChartAt STModel p).target,ContDiffAt ℝ ∞ (writtenTime W p) u)
    (hPair:H.g (γ t) (L (γ t)) (W (γ t))≠0) (hGram:horizonScreenGramDet (H.g (γ t)) (E 0 t) (E 1 t)≠0) :
    let Z:=writtenOriginalMarkedFrame γ L E p
    let G:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) p)
    ContDiffAt ℝ ∞ G (Z t) → ContDiffAt ℝ ∞ (H.originalMetricOfTwoMarkedTubeColumns p W v w) (0,(0,Z t)) := by
  dsimp only
  intro hG
  let e:=extChartAt STModel p
  let Y:=H.originalChartDoubleExponentialFromMarkedState p W
  let B:=e ∘ Y
  let Z:=writtenOriginalMarkedFrame γ L E p
  let G:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) p)
  let q:ℝ×((ℝ×ℝ)×OriginalMarkedFrameState):=(0,(0,Z t))
  let J:=fun (d:OriginalGeneratorTubeParameters) (u:NativeMarkedSlotState) => fderiv ℝ B u (genuineFourColumnMarkedInput (G u.2.2) d)
  obtain ⟨hr,hB⟩:=H.other_end_actual_genuine_frame_input_gives_the_original_written_double_exponential_and_source_germ_without_chart_normalization_hypotheses p γ L W E t hs hW hPair hGram
  have hSub:interior (Y ⁻¹' e.source)⊆Y ⁻¹' e.source:=interior_subset
  have hY:Y q∈e.source:=hSub hr
  have hJ(d:OriginalGeneratorTubeParameters):ContDiffAt ℝ ∞ (J d) q:=
    (actual_four_column_written_jet_depends_smoothly_even_on_the_test_direction B G q d hB hG).comp
      (f:=fun u:NativeMarkedSlotState => (u,d)) q (contDiffAt_id.prodMk contDiffAt_const)
  have hM₀:ContDiffAt ℝ ∞ (chartB (coordTensor H.g p)) (B q):=
    (actualChartB_smooth H.g H.g_smooth p).contDiffAt ((isOpen_extChartAt_target p).mem_nhds (e.map_source hY))
  have hB₀:ContDiffAt ℝ ∞ B q:=hB
  have hM:ContDiffAt ℝ ∞ (fun u => chartB (coordTensor H.g p) (B u)) q:=
    hM₀.comp (f:=B) q hB₀
  exact (hM.clm_apply (hJ v)).clm_apply (hJ w)

theorem ClassificationInput.other_end_actual_general_two_slot_marked_scalar_reads_the_true_written_pullback_metric_at_every_displaced_launch
    (H:ClassificationInput (M:=M) (S:=S)) (v w:OriginalGeneratorTubeParameters) (p:M) (γ:ℝ→M) (hγ:Continuous γ)
    (L W:(q:M)→TVec q) (E:Fin 2→ℝ→SpaceTimeModel) (q:OriginalGeneratorTubeParameters)
    (hs:γ q.2.2∈(extChartAt STModel p).source) :
    let e:=extChartAt STModel p
    let Z:=writtenOriginalMarkedFrame γ L E p
    let G:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector (fun t:M => -(H.g t (W t))) p)
    let B:=e ∘ H.originalChartDoubleExponentialFromMarkedState p W
    let Ψ:=H.originalMarkedOrbitTube γ L W E
    let I:=(q.1,(q.2.1,Z q.2.2))
    HasDerivAt Z (G (Z q.2.2)) q.2.2 → DifferentiableAt ℝ B I →
      H.originalMetricOfTwoMarkedTubeColumns p W v w I=immersionMetric (coordTensor H.g p) (e ∘ Ψ) q v w := by
  dsimp only
  intro hZ hB
  let e:=extChartAt STModel p
  let B:=e ∘ H.originalChartDoubleExponentialFromMarkedState p W
  let Z:=writtenOriginalMarkedFrame γ L E p
  let I:=(q.1,(q.2.1,Z q.2.2))
  let Ψ:=H.originalMarkedOrbitTube γ L W E
  let G:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector (fun t:M => -(H.g t (W t))) p)
  let J:=fun d:OriginalGeneratorTubeParameters => fderiv ℝ B I (genuineFourColumnMarkedInput (G (Z q.2.2)) d)
  have hv:B I=e (Ψ q):=congrArg e (H.other_end_original_written_and_physical_marked_tubes_agree_on_every_chart_of_the_real_frame p γ L W E q.2.2 hs q.2.1 q.1)
  have hJ:=H.other_end_actual_arbitrary_displaced_marked_orbit_column_agrees_with_the_original_full_tube_differential_on_its_source p γ hγ L W E q hs hZ hB
  have hCol(d:OriginalGeneratorTubeParameters):fderiv ℝ (e ∘ Ψ) q d=J d:=DFunLike.congr_fun hJ.fderiv d
  change chartB (coordTensor H.g p) (B I) (J v) (J w)=chartB (coordTensor H.g p) (e (Ψ q)) (fderiv ℝ (e ∘ Ψ) q v) (fderiv ℝ (e ∘ Ψ) q w)
  rw [hv,hCol,hCol]
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_any_two_true_tube_columns_have_a_smooth_marked_scalar_in_the_same_original_physical_metric
#print axioms EMClassification.ClassificationInput.other_end_actual_general_two_slot_marked_scalar_reads_the_true_written_pullback_metric_at_every_displaced_launch
