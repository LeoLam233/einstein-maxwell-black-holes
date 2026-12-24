import TOD6_OTHER_END_ACTUAL_THE_TRUE_LONGITUDINAL_METRIC_SLOT_HAS_A_UNIFORM_RADIAL_SECOND_DERIVATIVE_BOUND_ON_WHOLE_SEGMENTS_IN_A_SINGLE_PHYSICAL_CHART_FOR_EACH_ROUGH_COMPACT_MARKED_ORBIT_R4
import TOD6_OTHER_END_ACTUAL_IN_ANY_GENUINE_ORIGINAL_CHART_ROOM_THE_ACTUAL_PULLBACK_METRIC_ON_TWO_TUBE_COLUMNS_EQUALS_THE_SAME_INTRINSIC_SPACETIME_METRIC_ON_THE_TWO_PHYSICAL_MANIFOLD_DERIVATIVES
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 7500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The native longitudinal scalar has a uniform second radial derivative
bound throughout one true chart selected *before* traversing an entire
segment of launches. Roughness of the compact frame labels costs no jets. -/
theorem ClassificationInput.other_end_actual_intrinsic_physical_longitudinal_tube_metric_has_a_uniform_radial_hessian_in_a_single_chart_for_each_entire_closed_segment
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P] [CompactSpace P] [Nonempty P]
    (γ:P→ℝ→M) (hγ:∀ x,Continuous (γ x)) (hb:Continuous (fun x:P => γ x 0))
    (L W:(p:M)→TVec p) (E:P→Fin 2→ℝ→SpaceTimeModel)
    (hW:∀ j:M,∀ u∈(extChartAt STModel j).target,ContDiffAt ℝ ∞ (writtenTime W j) u)
    (hSc:∀ x:P,let p:=γ x 0;LightScreen (H.g p) (L p) (E x 0 0) (E x 1 0))
    (hPair:∀ x:P,let p:=γ x 0;H.g p (L p) (W p)≠0)
    (hState:∀ x:P,ContinuousAt (fun y:P => writtenOriginalMarkedFrame (γ y) L (E y) (γ x 0) 0) x)
    (hDyn:∀ x:P,∀ j:M,∀ t:ℝ,γ x t∈(extChartAt STModel j).source →
      let Z:=writtenOriginalMarkedFrame (γ x) L (E x) j
      let G:=originalMarkedFrameField (coordTensor H.g j) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) j)
      HasDerivAt Z (G (Z t)) t ∧ ContDiffAt ℝ ∞ G (Z t)) :
    ∃ I:Finset P,∃ δ C:ℝ,0<δ ∧ 0≤C ∧ ∀ y:P,∃ x∈I,∀ w:ℝ×(ℝ×ℝ),‖w‖<δ →
      let j:=γ x 0
      let Z:=writtenOriginalMarkedFrame (γ y) L (E y) j 0
      let q:NativeMarkedSlotState:=(w.1,(w.2,Z))
      let v:OriginalGeneratorTubeParameters:=(w.1,(w.2,0))
      let f:=H.originalGSSAtMarkedTubeState j W
      let Ψ:=H.originalMarkedOrbitTube (γ y) L W (E y)
      let d:OriginalGeneratorTubeParameters:=(0,(0,1))
      ContDiffAt ℝ (1+1) f q ∧ f q=H.g (Ψ v) (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel Ψ v d)
        (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel Ψ v d) ∧
        |actualMarkedSlotRadialJet (actualMarkedSlotRadialJet f) q|≤C := by
  let p:=fun x:P => γ x 0
  let e:=fun x:P => extChartAt STModel (p x)
  let Y:=fun x:P => H.originalChartDoubleExponentialFromMarkedState (p x) W
  let B:=fun x:P => (e x) ∘ (Y x)
  let S:=fun x:P => H.originalGSSAtMarkedTubeState (p x) W
  let Z:=fun (x y:P) => writtenOriginalMarkedFrame (γ y) L (E y) (p x) 0
  let A:=fun (x:P) (z:(ℝ×(ℝ×ℝ))×P) => ((z.1.1,(z.1.2,Z x z.2)):NativeMarkedSlotState)
  let T:=fun (z:(ℝ×(ℝ×ℝ))×P) => ((z.1.1,(z.1.2,0)):OriginalGeneratorTubeParameters)
  let Ψ:=fun y:P => H.originalMarkedOrbitTube (γ y) L W (E y)
  let d:OriginalGeneratorTubeParameters:=(0,(0,1))
  let J:=fun x:P => actualMarkedSlotRadialJet (actualMarkedSlotRadialJet (S x))
  let Q:=fun (x:P) (z:(ℝ×(ℝ×ℝ))×P) => J x (A x z)
  let R:=fun (x:P) (z:(ℝ×(ℝ×ℝ))×P) => ContDiffAt ℝ (1+1) (S x) (A x z) ∧
    S x (A x z)=H.g (Ψ z.2 (T z)) (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel (Ψ z.2) (T z) d)
      (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel (Ψ z.2) (T z) d)
  have hMesh:∃ I:Finset P,∃ δ C:ℝ,0<δ ∧ 0≤C ∧ ∀ y:P,∃ x∈I,∀ w:ℝ×(ℝ×ℝ),‖w‖<δ → R x (w,y) ∧ |Q x (w,y)|≤C:=by
    apply horizon_actual_fixed_mark_chooses_one_of_finitely_many_original_charts_before_all_offsets_and_derivative_bounds Q R
    intro x
    let z₀:((ℝ×(ℝ×ℝ))×P):=(0,x)
    let q:=A x z₀
    have hs:p x∈(e x).source:=mem_extChartAt_source _
    have hg:horizonScreenGramDet (H.g (p x)) (E x 0 0) (E x 1 0)≠0:=
      (congrArg₂ (·-·) (congrArg₂ (·*·) (hSc x).XX (hSc x).YY) (congrArg (fun r:ℝ => r^2) (hSc x).XY)).trans_ne (by norm_num)
    have hY:=H.other_end_actual_genuine_frame_input_gives_the_original_written_double_exponential_and_source_germ_without_chart_normalization_hypotheses (p x) (γ x) L W (E x) 0 hs (hW _) (hPair x) hg
    have hS:ContDiffAt ℝ ∞ (S x) q:=H.other_end_actual_own_longitudinal_metric_slot_is_smooth_in_all_marked_data_at_the_true_incoming_frame
      (p x) (γ x) L W (E x) 0 hs (hW _) (hPair x) hg (hDyn x (p x) 0 hs).2
    have hJ₁:ContDiffAt ℝ ∞ (actualMarkedSlotRadialJet (S x)) q:=(hS.fderiv_right (by simp)).clm_apply contDiffAt_const
    have hJ₂:ContDiffAt ℝ ∞ (J x) q:=(hJ₁.fderiv_right (by simp)).clm_apply contDiffAt_const
    have hA:ContinuousAt (A x) z₀:=continuous_fst.fst.continuousAt.prodMk (continuous_fst.snd.continuousAt.prodMk
      (ContinuousAt.comp (g:=fun y:P => Z x y) (f:=Prod.snd) (hState x) (continuous_snd.continuousAt (x:=z₀))))
    have hq:ContinuousAt (fun z => |Q x z|) z₀:=(hJ₂.continuousAt.comp (f:=A x) hA).abs
    have hh:∀ᶠ z in 𝓝 z₀,abs (Q x z) < abs (Q x z₀) + 1:=hq.eventually (Iio_mem_nhds (lt_add_of_pos_right _ zero_lt_one))
    have hB:ContDiffAt ℝ (1+1) (B x) q:=hY.2.of_le (by simp)
    have hBB:∀ᶠ z in 𝓝 z₀,ContDiffAt ℝ (1+1) (B x) (A x z):=hA.tendsto.eventually (hB.eventually (by norm_num))
    have hUY:∀ᶠ z in 𝓝 z₀,A x z∈interior ((Y x) ⁻¹' (e x).source):=
      hA.preimage_mem_nhds (isOpen_interior.mem_nhds hY.1)
    have hS₂:ContDiffAt ℝ (1+1) (S x) q:=hS.of_le (by simp)
    have hSS:∀ᶠ z in 𝓝 z₀,ContDiffAt ℝ (1+1) (S x) (A x z):=hA.tendsto.eventually (hS₂.eventually (by norm_num))
    have hSource:∀ᶠ z:(ℝ×(ℝ×ℝ))×P in 𝓝 z₀,p z.2∈(e x).source:=
      (hb.comp continuous_snd).continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source (p x)).mem_nhds hs)
    refine ⟨|Q x z₀|+1,by positivity,?_⟩
    filter_upwards [hh,hBB,hSS,hSource,hUY] with z hq' hB' hS' hs' hu'
    refine ⟨⟨hS',?_⟩,hq'.le⟩
    have hEq:=H.other_end_actual_marked_state_GSS_equals_the_genuine_pulled_back_longitudinal_component_at_every_own_launch (p x) (γ z.2)
      (hγ z.2) L W (E z.2) (T z) hs' (hDyn z.2 (p x) 0 hs').1 (hB'.differentiableAt (by norm_num))
    have hz:ContDiffAt ℝ (1+1) (writtenOriginalMarkedFrame (γ z.2) L (E z.2) (p x)) 0:=
      (H.other_end_actual_owned_real_generator_and_both_screen_slots_are_jointly_smooth_in_original_time_on_each_true_chart
        (γ z.2) (hγ z.2) L (E z.2) (fun q:M => -(H.g q (W q))) (p x) 0 hs' (fun s => hDyn z.2 (p x) s)).of_le (by simp)
    obtain ⟨hSource',hFold⟩:=H.other_end_actual_every_physical_launch_in_the_true_marked_chart_room_has_its_C2_tube_and_its_own_source_neighborhood
      (p x) (γ z.2) (hγ z.2) L W (E z.2) (T z) hs' hu' hB' hz
    exact hEq.trans (H.other_end_actual_written_metric_of_any_two_tube_columns_is_the_intrinsic_same_spacetime_metric_on_the_genuine_manifold_derivatives
      (p x) (Ψ z.2) (T z) d d hSource' (hFold.differentiableAt (by norm_num))).2
  obtain ⟨I,δ,C,hδ,hC,h⟩:=hMesh
  refine ⟨I,δ,C,hδ,hC,?_⟩
  intro y
  obtain ⟨x,hx,hx'⟩:=h y
  refine ⟨x,hx,?_⟩
  intro w hw
  exact ⟨(hx' w hw).1.1,(hx' w hw).1.2,(hx' w hw).2⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_intrinsic_physical_longitudinal_tube_metric_has_a_uniform_radial_hessian_in_a_single_chart_for_each_entire_closed_segment
