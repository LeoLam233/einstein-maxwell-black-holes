import TOD6_OTHER_END_ACTUAL_THE_SAME_UNIFORM_RADIAL_HESSIAN_AND_ONE_FIXED_CHART_PER_MARK_HOLD_FOR_THE_INTRINSIC_PHYSICAL_GSS_OF_THE_REAL_FOUR_DIMENSIONAL_TUBE_WITHOUT_CHANGING_CHARTS_OR_RENAMING_VELOCITIES
import TOD6_OTHER_END_ACTUAL_EVERY_MIXED_OR_SPATIAL_SLOT_OF_THE_ACTUAL_FOUR_COLUMN_TUBE_METRIC_IS_ONE_SMOOTH_OPEN_MARKED_STATE_SCALAR_WITH_THE_SAME_TWO_FRECHET_COLUMNS_AND_REAL_SPACETIME_TENSOR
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
theorem ClassificationInput.other_end_actual_any_two_genuine_columns_with_fixed_scalar_on_the_marked_axis_have_a_uniform_intrinsic_metric_neighborhood_for_every_tolerance
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P] [CompactSpace P] [Nonempty P]
    (d₁ d₂:OriginalGeneratorTubeParameters) (γ:P→ℝ→M) (hγ:∀ x,Continuous (γ x)) (hb:Continuous (fun x:P => γ x 0))
    (L W:(p:M)→TVec p) (E:P→Fin 2→ℝ→SpaceTimeModel)
    (hW:∀ j:M,∀ u∈(extChartAt STModel j).target,ContDiffAt ℝ ∞ (writtenTime W j) u)
    (hSc:∀ x:P,let p:=γ x 0;LightScreen (H.g p) (L p) (E x 0 0) (E x 1 0))
    (hPair:∀ x:P,let p:=γ x 0;H.g p (L p) (W p)≠0)
    (hState:∀ x:P,ContinuousAt (fun y:P => writtenOriginalMarkedFrame (γ y) L (E y) (γ x 0) 0) x)
    (hDyn:∀ x:P,∀ j:M,∀ t:ℝ,γ x t∈(extChartAt STModel j).source →
      let Z:=writtenOriginalMarkedFrame (γ x) L (E x) j
      let G:=originalMarkedFrameField (coordTensor H.g j) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) j)
      HasDerivAt Z (G (Z t)) t ∧ ContDiffAt ℝ ∞ G (Z t))
    (k ε:ℝ) (hε:0<ε)
    (h0:∀ y:P,let Ψ:=H.originalMarkedOrbitTube (γ y) L W (E y)
      H.g (Ψ (0,(0,0))) (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel Ψ (0,(0,0)) d₁) (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel Ψ (0,(0,0)) d₂)=k):
    ∃ δ>0,∀ w:ℝ×(ℝ×ℝ),‖w‖<δ → ∀ y:P,
      let Ψ:=H.originalMarkedOrbitTube (γ y) L W (E y)
      let q:OriginalGeneratorTubeParameters:=(w.1,(w.2,0))
      |H.g (Ψ q) (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel Ψ q d₁) (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel Ψ q d₂)-k|<ε := by
  let p:=fun x:P => γ x 0
  let e:=fun x:P => extChartAt STModel (p x)
  let Y:=fun x:P => H.originalChartDoubleExponentialFromMarkedState (p x) W
  let B:=fun x:P => (e x) ∘ (Y x)
  let S:=fun x:P => H.originalMetricOfTwoMarkedTubeColumns (p x) W d₁ d₂
  let Z:=fun (x y:P) => writtenOriginalMarkedFrame (γ y) L (E y) (p x) 0
  let A:=fun (x:P) (z:(ℝ×(ℝ×ℝ))×P) => ((z.1.1,(z.1.2,Z x z.2)):NativeMarkedSlotState)
  let T:=fun (z:(ℝ×(ℝ×ℝ))×P) => ((z.1.1,(z.1.2,0)):OriginalGeneratorTubeParameters)
  let Ψ:=fun y:P => H.originalMarkedOrbitTube (γ y) L W (E y)
  let Q:=fun z:(ℝ×(ℝ×ℝ))×P => H.g (Ψ z.2 (T z)) (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel (Ψ z.2) (T z) d₁) (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel (Ψ z.2) (T z) d₂)
  let Ω: Set ((ℝ×(ℝ×ℝ))×P):={z | |Q z-k|<ε}
  have Haxis:∀ x:P,((0,x):((ℝ×(ℝ×ℝ))×P))∈interior Ω:=by
    intro x
    let z₀:((ℝ×(ℝ×ℝ))×P):=(0,x)
    let q:=A x z₀
    have hs:p x∈(e x).source:=mem_extChartAt_source _
    have hg:horizonScreenGramDet (H.g (p x)) (E x 0 0) (E x 1 0)≠0:=
      (congrArg₂ (·-·) (congrArg₂ (·*·) (hSc x).XX (hSc x).YY) (congrArg (fun r:ℝ => r^2) (hSc x).XY)).trans_ne (by norm_num)
    have hY:=H.other_end_actual_genuine_frame_input_gives_the_original_written_double_exponential_and_source_germ_without_chart_normalization_hypotheses (p x) (γ x) L W (E x) 0 hs (hW _) (hPair x) hg
    have hS:ContDiffAt ℝ ∞ (S x) q:=H.other_end_actual_any_two_true_tube_columns_have_a_smooth_marked_scalar_in_the_same_original_physical_metric
      d₁ d₂ (p x) (γ x) L W (E x) 0 hs (hW _) (hPair x) hg (hDyn x (p x) 0 hs).2
    have hA:ContinuousAt (A x) z₀:=continuous_fst.fst.continuousAt.prodMk (continuous_fst.snd.continuousAt.prodMk
      (ContinuousAt.comp (g:=fun y:P => Z x y) (f:=Prod.snd) (hState x) (continuous_snd.continuousAt (x:=z₀))))
    have hB:ContDiffAt ℝ (1+1) (B x) q:=hY.2.of_le (by simp)
    have hBB:∀ᶠ z in 𝓝 z₀,ContDiffAt ℝ (1+1) (B x) (A x z):=hA.tendsto.eventually (hB.eventually (by norm_num))
    have hUY:∀ᶠ z in 𝓝 z₀,A x z∈interior ((Y x) ⁻¹' (e x).source):=
      hA.preimage_mem_nhds (isOpen_interior.mem_nhds hY.1)
    have hS₂:ContDiffAt ℝ (1+1) (S x) q:=hS.of_le (by simp)
    have hSS:∀ᶠ z in 𝓝 z₀,ContDiffAt ℝ (1+1) (S x) (A x z):=hA.tendsto.eventually (hS₂.eventually (by norm_num))
    have hSource:∀ᶠ z:(ℝ×(ℝ×ℝ))×P in 𝓝 z₀,p z.2∈(e x).source:=
      (hb.comp continuous_snd).continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source (p x)).mem_nhds hs)
    have heq:Q =ᶠ[𝓝 z₀] (S x) ∘ (A x):=by
      filter_upwards [hBB,hSource,hUY] with z hB' hs' hu'
      have hEq:=H.other_end_actual_general_two_slot_marked_scalar_reads_the_true_written_pullback_metric_at_every_displaced_launch d₁ d₂ (p x) (γ z.2)
        (hγ z.2) L W (E z.2) (T z) hs' (hDyn z.2 (p x) 0 hs').1 (hB'.differentiableAt (by norm_num))
      have hz:ContDiffAt ℝ (1+1) (writtenOriginalMarkedFrame (γ z.2) L (E z.2) (p x)) 0:=
        (H.other_end_actual_owned_real_generator_and_both_screen_slots_are_jointly_smooth_in_original_time_on_each_true_chart
          (γ z.2) (hγ z.2) L (E z.2) (fun q:M => -(H.g q (W q))) (p x) 0 hs' (fun s => hDyn z.2 (p x) s)).of_le (by simp)
      obtain ⟨hSource',hFold⟩:=H.other_end_actual_every_physical_launch_in_the_true_marked_chart_room_has_its_C2_tube_and_its_own_source_neighborhood
        (p x) (γ z.2) (hγ z.2) L W (E z.2) (T z) hs' hu' hB' hz
      exact (hEq.trans (H.other_end_actual_written_metric_of_any_two_tube_columns_is_the_intrinsic_same_spacetime_metric_on_the_genuine_manifold_derivatives
        (p x) (Ψ z.2) (T z) d₁ d₂ hSource' (hFold.differentiableAt (by norm_num))).2).symm
    have hQ:ContinuousAt Q z₀:=(hS.continuousAt.comp (f:=A x) hA).congr_of_eventuallyEq heq
    have hK:Q z₀=k:=h0 x
    have heps:|Q z₀-k|<ε:=by rw [hK,sub_self,abs_zero];exact hε
    exact mem_interior_iff_mem_nhds.mpr ((hQ.sub continuousAt_const).abs.eventually (Iio_mem_nhds heps))
  obtain ⟨δ,hδ,hU⟩:=horizon_generator_compact_frame_common_open_radius (interior Ω) isOpen_interior Haxis
  exact ⟨δ,hδ,fun w hw y => (show (w,y)∈Ω from interior_subset (hU w hw y))⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_any_two_genuine_columns_with_fixed_scalar_on_the_marked_axis_have_a_uniform_intrinsic_metric_neighborhood_for_every_tolerance
