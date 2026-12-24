import TOD6_OTHER_END_ACTUAL_ALL_FOUR_COLUMNS_OF_THE_ORIGINAL_TUBE_DIFFERENTIAL_ARE_ONE_SMOOTH_VARIABLE_TEST_DIRECTION_JET_OF_THE_WRITTEN_DOUBLE_EXPONENTIAL_AND_NATIVE_FRAME_VELOCITY_R2
import TOD6_OTHER_END_ACTUAL_EVERY_ORIGINAL_CHART_RECONSTRUCTION_OF_THE_WRITTEN_MARKED_FRAME_RETURNS_THE_VERY_SAME_PHYSICAL_DOUBLE_EXPONENTIAL_AT_ALL_LAUNCHES_AND_TRANSVERSE_HEIGHTS_R3
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- True full Jacobian from the incoming marked state. No smooth structure
is imposed on the compact set of labels. The test vector may move too.
At all nearby times and launches this is the differential of the very
same canonical physical tube; the chart equality is used on a neighborhood. -/
theorem ClassificationInput.other_end_actual_joint_written_four_column_jet_is_the_true_native_orbit_differential_throughout_a_common_local_room
    (H:ClassificationInput (M:=M) (S:=S)) (j:M) (γ:ℝ→M) (hγ:Continuous γ)
    (L W:(a:M)→TVec a) (E:Fin 2→ℝ→SpaceTimeModel) (s:ℝ)
    (hs:γ s∈(extChartAt STModel j).source)
    (hW:∀ u∈(extChartAt STModel j).target,ContDiffAt ℝ ∞ (writtenTime W j) u)
    (hPair:let x:=writtenOriginalMarkedFrame γ L E j s;let a:=(extChartAt STModel j).symm x.1.1
      H.g a (chartBackward j a x.1.2) (W a)≠0)
    (hGram:let x:=writtenOriginalMarkedFrame γ L E j s;let a:=(extChartAt STModel j).symm x.1.1
      horizonScreenGramDet (H.g a) (chartBackward j a x.2.1) (chartBackward j a x.2.2)≠0)
    (hJ:∀ t:ℝ,γ t∈(extChartAt STModel j).source →
      let Z:=writtenOriginalMarkedFrame γ L E j
      let G:=originalMarkedFrameField (coordTensor H.g j) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) j)
      HasDerivAt Z (G (Z t)) t ∧ ContDiffAt ℝ ∞ G (Z t)) :
    let e:=extChartAt STModel j
    let B:=e ∘ H.originalChartDoubleExponentialFromMarkedState j W
    let Z:=writtenOriginalMarkedFrame γ L E j
    let G:=originalMarkedFrameField (coordTensor H.g j) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) j)
    let I:=fun q:ℝ×((ℝ×ℝ)×ℝ) => (q.1,(q.2.1,Z q.2.2))
    let J:=fun u:ℝ×((ℝ×ℝ)×OriginalMarkedFrameState) => (fderiv ℝ B u).comp (genuineFourColumnMarkedInput (G u.2.2))
    (∀ v:ℝ×((ℝ×ℝ)×ℝ),ContDiffAt ℝ ∞ (fun u:(ℝ×((ℝ×ℝ)×OriginalMarkedFrameState))×(ℝ×((ℝ×ℝ)×ℝ)) => J u.1 u.2) ((0,(0,Z s)),v)) ∧
    ∀ᶠ q:ℝ×((ℝ×ℝ)×ℝ) in 𝓝 (0,(0,s)),HasFDerivAt (e ∘ H.originalMarkedOrbitTube γ L W E) (J (I q)) q := by
  let e:=extChartAt STModel j
  let B:=e ∘ H.originalChartDoubleExponentialFromMarkedState j W
  let Z:=writtenOriginalMarkedFrame γ L E j
  let G:=originalMarkedFrameField (coordTensor H.g j) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) j)
  let I:=fun q:ℝ×((ℝ×ℝ)×ℝ) => (q.1,(q.2.1,Z q.2.2))
  let z:ℝ×((ℝ×ℝ)×ℝ):=(0,(0,s))
  have hB:ContDiffAt ℝ ∞ B (I z):=(H.other_end_actual_true_two_stage_tube_is_smooth_in_the_open_written_ambient_frame_state_with_its_own_original_metric j (Z s) W (e.map_source hs) hW hPair hGram).2.2.1
  refine ⟨fun v => actual_four_column_written_jet_depends_smoothly_even_on_the_test_direction B G (I z) v hB (hJ s hs).2,?_⟩
  have hc:ContinuousAt I z:=continuous_fst.continuousAt.prodMk (continuous_snd.fst.continuousAt.prodMk
    (ContinuousAt.comp (g:=Z) (f:=fun q:ℝ×((ℝ×ℝ)×ℝ) => q.2.2) (hJ s hs).1.continuousAt continuous_snd.snd.continuousAt))
  have h1:ContDiffAt ℝ 1 B (I z):=hB.of_le (by simp)
  have ha:∀ᶠ q in 𝓝 z,ContDiffAt ℝ 1 B (I q):=hc.tendsto.eventually (h1.eventually (by norm_num))
  have hP (q:ℝ×((ℝ×ℝ)×ℝ)) (hq:γ q.2.2∈e.source):∀ᶠ y in 𝓝 q,γ y.2.2∈e.source:=
    (hγ.comp continuous_snd.snd).continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source j).mem_nhds hq)
  filter_upwards [ha,hP z hs] with q hD hS
  have hd:=actual_full_four_column_derivative_of_a_native_orbit_tube_in_one_original_written_chart B G Z q (hJ q.2.2 hS).1 (hD.differentiableAt (by norm_num))
  apply hd.congr_of_eventuallyEq
  filter_upwards [hP q hS] with y hy
  exact congrArg e (H.other_end_original_written_and_physical_marked_tubes_agree_on_every_chart_of_the_real_frame j γ L W E y.2.2 hy y.2.1 y.1).symm

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_joint_written_four_column_jet_is_the_true_native_orbit_differential_throughout_a_common_local_room
