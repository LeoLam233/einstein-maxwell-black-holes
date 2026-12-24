import TOD6_OTHER_END_ACTUAL_THE_TRUE_LONGITUDINAL_METRIC_SLOT_HAS_A_UNIFORM_RADIAL_SECOND_DERIVATIVE_BOUND_ON_WHOLE_SEGMENTS_IN_A_SINGLE_PHYSICAL_CHART_FOR_EACH_ROUGH_COMPACT_MARKED_ORBIT_R4
import TOD6_OTHER_END_ACTUAL_EITHER_ORDINARY_TIME_SIDE_HAS_NONNEGATIVE_ORIGINAL_STATIONARY_SQUARE_AT_THE_TRUE_POINT
import TOD6_OTHER_END_ACTUAL_THE_FIRST_EXPONENTIAL_DISK_CURVE_AND_ITS_PARALLEL_RADIAL_GENERATOR_RESTART_AT_THE_IDENTICAL_PHYSICAL_MARKED_STATE_FOR_EVERY_LAUNCH_WITH_ONE_TIME_GERM
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5200
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.other_end_actual_the_physical_two_stage_tube_is_jointly_continuous_at_each_axis_point_even_for_rough_incoming_frame_labels
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P]
    (γ:P→ℝ→M) (hb:Continuous (fun z:P => γ z 0)) (L W:(p:M)→TVec p) (E:P→Fin 2→ℝ→SpaceTimeModel)
    (hW:∀ p:M,∀ t∈(extChartAt STModel p).target,ContDiffAt ℝ ∞ (writtenTime W p) t)
    (hPair:∀ x:P,let b:=γ x 0;H.g b (L b) (W b)≠0)
    (hSc:∀ x:P,let b:=γ x 0;LightScreen (H.g b) (L b) (E x 0 0) (E x 1 0))
    (hSt:∀ x:P,ContinuousAt (fun y:P => writtenOriginalMarkedFrame (γ y) L (E y) (γ x 0) 0) x)
    (x:P) :
    let Φ:=fun z:(ℝ×(ℝ×ℝ))×P => H.originalMarkedOrbitTube (γ z.2) L W (E z.2) (z.1.1,(z.1.2,0))
    ContinuousAt Φ (0,x) ∧ Φ (0,x)=γ x 0 := by
  let b:=fun z:P => γ z 0
  let Φ:=fun z:(ℝ×(ℝ×ℝ))×P => H.originalMarkedOrbitTube (γ z.2) L W (E z.2) (z.1.1,(z.1.2,0))
  let p:=b x
  let e:=extChartAt STModel p
  let Z:=fun y:P => writtenOriginalMarkedFrame (γ y) L (E y) p 0
  let z:((ℝ×(ℝ×ℝ))×P):=(0,x)
  let q:NativeMarkedSlotState:=(0,(0,Z x))
  let A:=fun t:(ℝ×(ℝ×ℝ))×P => ((t.1.1,(t.1.2,Z t.2)):NativeMarkedSlotState)
  let Y:=H.originalChartDoubleExponentialFromMarkedState p W
  have hs:b x∈e.source:=mem_extChartAt_source _
  have hg:horizonScreenGramDet (H.g p) (E x 0 0) (E x 1 0)≠0:=
    (congrArg₂ (·-·) (congrArg₂ (·*·) (hSc x).XX (hSc x).YY) (congrArg (fun r:ℝ => r^2) (hSc x).XY)).trans_ne (by norm_num)
  obtain ⟨hIn,hD⟩:=H.other_end_actual_genuine_frame_input_gives_the_original_written_double_exponential_and_source_germ_without_chart_normalization_hypotheses
    p (γ x) L W (E x) 0 hs (hW p) (hPair x) hg
  have hIn':q∈interior (Y ⁻¹' e.source):=hIn
  have hAt:Y q∈e.source:=(show q∈Y ⁻¹' e.source from interior_subset hIn')
  have he:= (continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds (e.map_source hAt))
  have hDY:ContinuousAt Y q:=by
    have hc:ContinuousAt (e ∘ Y) q:=hD.continuousAt
    apply (he.comp (f:=e ∘ Y) hc).congr_of_eventuallyEq
    filter_upwards [mem_interior_iff_mem_nhds.mp hIn'] with t ht
    exact (e.left_inv ht).symm
  have hA:ContinuousAt A z:=continuous_fst.fst.continuousAt.prodMk (continuous_fst.snd.continuousAt.prodMk
    (ContinuousAt.comp (g:=Z) (f:=Prod.snd) (hSt x) (continuous_snd.continuousAt (x:=z))))
  have hSource:∀ᶠ t:(ℝ×(ℝ×ℝ))×P in 𝓝 z,b t.2∈e.source:=
    (hb.comp continuous_snd).continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds hs)
  have hAgree:Φ=ᶠ[𝓝 z] Y ∘ A:=by
    filter_upwards [hSource] with t ht
    exact (H.other_end_original_written_and_physical_marked_tubes_agree_on_every_chart_of_the_real_frame p (γ t.2) L W (E t.2) 0 ht t.1.2 t.1.1).symm
  have hF:ContinuousAt Φ z:=(hDY.comp (f:=A) hA).congr_of_eventuallyEq hAgree
  have hq:Φ z=b x:=by
    have h0:=H.original_marked_orbit_tube_at_zero_height_is_always_its_actual_first_exponential_disk (γ x) L W (E x) 0 0
    have hd:H.originalMarkedOrbitDisk (γ x) (E x) 0 0=b x:=by
      change H.actualExpBase (b x,genuineScreenDiskLaunch (E x 0 0) (E x 1 0) 0)=b x
      rw [map_zero]
      exact congrArg Prod.fst (H.actualExpPhase_zero_launch (b x))
    exact h0.trans hd
  exact ⟨hF,hq⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_the_physical_two_stage_tube_is_jointly_continuous_at_each_axis_point_even_for_rough_incoming_frame_labels
