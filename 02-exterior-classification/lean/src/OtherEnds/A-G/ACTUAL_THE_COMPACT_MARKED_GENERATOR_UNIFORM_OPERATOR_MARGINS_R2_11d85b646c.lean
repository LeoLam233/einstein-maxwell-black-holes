import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_NATIVE_TWO_STAGE_TUBE_DEPENDS_CONTINUOUSLY_ON_ITS_ROUGH_MARK_ALONG_THE_ZERO_HEIGHT_AND_ZERO_SCREEN_SECTION_IN_THE_ORIGINAL_PHYSICAL_TOPOLOGY
import TOD6_OTHER_END_ACTUAL_THE_TRUE_MARKED_GENERATOR_HAS_ONE_OPEN_ROOM_OF_ALL_NEARBY_FRAME_STATES_WHERE_THE_FULL_FOUR_COLUMN_DOUBLE_EXPONENTIAL_IS_BOUNDED_ABOVE_AND_BOUNDED_BELOW_R2
import TOD6_OTHER_END_ACTUAL_THE_SAME_TRUE_WRITTEN_JACOBIAN_IS_THE_ACTUAL_FULL_FRECHET_DERIVATIVE_AT_ANY_IN_CHART_LAUNCH_OF_A_REAL_MARKED_GENERATOR_NOT_ONLY_AT_THE_AXIS_R2
import TOD6_OTHER_END_ACTUAL_THE_TRUE_ORBIT_PARAMETERIZATION_INHERITS_C2_AND_PHYSICAL_CHART_SOURCE_AT_EVERY_DISPLACEMENT_INSIDE_ITS_WRITTEN_MARKED_STATE_ROOM_R2
import TOD6_OTHER_END_ACTUAL_ONE_COMMON_RADIUS_AND_TWO_PHYSICAL_JACOBIAN_MARGINS_SURVIVE_THE_FINITE_GENUINE_CHART_COVER_OF_A_COMPACT_ROUGH_FRAME_CARRIER_R2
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

/-- One common offset and both operator margins, in finitely many real
charts, for the displaced physical double exponential on every incoming
original screen. The chosen chart works for all unit vectors simultaneously. -/
theorem ClassificationInput.other_end_actual_compact_genuine_four_column_tube_atlas_owns_closed_physical_buffers_in_its_own_charts_with_both_uniform_prices
    [T2Space M] (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P] [CompactSpace P] [Nonempty P]
    (γ:P→ℝ→M) (hγ:∀ x,Continuous (γ x)) (hb:Continuous (fun x:P => γ x 0))
    (L W:(p:M)→TVec p) (E:P→Fin 2→ℝ→SpaceTimeModel)
    (hW:∀ j:M,∀ u∈(extChartAt STModel j).target,ContDiffAt ℝ ∞ (writtenTime W j) u)
    (hSc:∀ x:P,let p:=γ x 0;LightScreen (H.g p) (L p) (E x 0 0) (E x 1 0))
    (hNull:∀ x:P,let p:=γ x 0;H.g p (L p) (L p)=0)
    (hPair:∀ x:P,let p:=γ x 0;H.g p (L p) (W p)≠0)
    (hF:∀ x:P,let p:=γ x 0;H.g p (L p) (H.timeDirection p)<0)
    (hState:∀ x:P,ContinuousAt (fun y:P => writtenOriginalMarkedFrame (γ y) L (E y) (γ x 0) 0) x)
    (hDyn:∀ x:P,∀ j:M,∀ t:ℝ,γ x t∈(extChartAt STModel j).source →
      let Z:=writtenOriginalMarkedFrame (γ x) L (E x) j
      let G:=originalMarkedFrameField (coordTensor H.g j) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) j)
      HasDerivAt Z (G (Z t)) t ∧ ContDiffAt ℝ ∞ G (Z t)) :
    ∃ W₀:P→Set M,(∀ x:P,IsClosed (W₀ x) ∧ W₀ x⊆(extChartAt STModel (γ x 0)).source) ∧
      ∃ I:Finset P,∃ δ a C:ℝ,0<δ ∧ 0<a ∧ 0<C ∧ ∀ w:ℝ×(ℝ×ℝ),‖w‖<δ → ∀ y:P,∃ x∈I,
      let e:=extChartAt STModel (γ x 0)
      let Ψ:=H.originalMarkedOrbitTube (γ y) L W (E y)
      let z:OriginalGeneratorTubeParameters:=(w.1,(w.2,0))
      (Ψ z∈W₀ x ∧ (∀ᶠ v in 𝓝 z,Ψ v∈e.source) ∧ ContDiffAt ℝ (1+1) (e ∘ Ψ) z) ∧
        ∀ v:OriginalGeneratorTubeParameters,‖v‖=1 → a≤‖fderiv ℝ (e ∘ Ψ) z v‖ ∧ ‖fderiv ℝ (e ∘ Ψ) z v‖≤C := by
  let j:=fun x:P => γ x 0
  let e:=fun x:P => extChartAt STModel (j x)
  let Y:=fun x:P => H.originalChartDoubleExponentialFromMarkedState (j x) W
  let B:=fun x:P => (e x) ∘ (Y x)
  let Z:=fun (x y:P) => writtenOriginalMarkedFrame (γ y) L (E y) (j x)
  let lam:=fun q:M => -(H.g q (W q))
  let G:=fun x:P => originalMarkedFrameField (coordTensor H.g (j x)) (horizonFrameWrittenCovector lam (j x))
  let I:=fun (x:P) (z:(ℝ×(ℝ×ℝ))×P) => (z.1.1,(z.1.2,Z x z.2 0))
  let V:=fun (z:(ℝ×(ℝ×ℝ))×P) => ((z.1.1,(z.1.2,0)):OriginalGeneratorTubeParameters)
  let Ψ:=fun y:P => H.originalMarkedOrbitTube (γ y) L W (E y)
  let Q:=fun (x:P) (z:(ℝ×(ℝ×ℝ))×P) (v:OriginalGeneratorTubeParameters) => ‖fderiv ℝ ((e x) ∘ Ψ z.2) (V z) v‖
  let _ : LocallyCompactSpace M:=ChartedSpace.locallyCompactSpace SpaceTimeModel M
  have ex(x:P):∃ K:Set M,IsCompact K ∧ j x∈interior K ∧ K⊆(e x).source:=exists_compact_subset (isOpen_extChartAt_source (j x)) (mem_extChartAt_source _)
  choose W₀ hK hI hSub using ex
  refine ⟨W₀,fun x => ⟨(hK x).isClosed,hSub x⟩,?_⟩
  let R:=fun (x:P) (z:(ℝ×(ℝ×ℝ))×P) => Ψ z.2 (V z)∈W₀ x ∧ (∀ᶠ v in 𝓝 (V z),Ψ z.2 v∈(e x).source) ∧ ContDiffAt ℝ (1+1) ((e x) ∘ Ψ z.2) (V z)
  apply horizon_actual_rough_compact_frame_carrier_has_one_common_offset_and_two_sided_price_in_finitely_many_genuine_charts Q R
  intro x
  let p:=j x
  let z₀:((ℝ×(ℝ×ℝ))×P):=(0,x)
  have hs:p∈(e x).source:=mem_extChartAt_source _
  have hg:horizonScreenGramDet (H.g p) (E x 0 0) (E x 1 0)≠0:=
    (congrArg₂ (·-·) (congrArg₂ (·*·) (hSc x).XX (hSc x).YY) (congrArg (fun r:ℝ => r^2) (hSc x).XY)).trans_ne (by norm_num)
  have hY:=H.other_end_actual_genuine_frame_input_gives_the_original_written_double_exponential_and_source_germ_without_chart_normalization_hypotheses p (γ x) L W (E x) 0 hs (hW p) (hPair x) hg
  obtain ⟨d,a,c,hd,ha,hc,hBox⟩:=H.other_end_actual_the_real_ordinary_marked_axis_pays_two_sided_uniform_control_on_all_directions_in_a_whole_original_frame_room (γ x) (hγ x) L W (E x) 0 (hW p) (hSc x) (hNull x) (hPair x) (hF x) (hDyn x p)
  have hIc:ContinuousAt (I x) z₀:=continuous_fst.fst.continuousAt.prodMk (continuous_fst.snd.continuousAt.prodMk
    (ContinuousAt.comp (g:=fun y:P => Z x y 0) (f:=Prod.snd) (hState x) (continuous_snd.continuousAt (x:=z₀))))
  have hRoom:∀ᶠ z in 𝓝 z₀,I x z∈interior ((Y x) ⁻¹' (e x).source):=
    hIc.preimage_mem_nhds (isOpen_interior.mem_nhds hY.1)
  have hC2:ContDiffAt ℝ (1+1) (B x) (I x z₀):=hY.2.of_le (by simp)
  have hBNear:∀ᶠ z in 𝓝 z₀,ContDiffAt ℝ (1+1) (B x) (I x z):=hIc.tendsto.eventually (hC2.eventually (by norm_num))
  have hClose:∀ᶠ z in 𝓝 z₀,‖I x z-I x z₀‖<d:=by
    have hN:ContinuousAt (fun z => ‖I x z-I x z₀‖) z₀:=(hIc.sub continuousAt_const).norm
    exact hN.eventually (Iio_mem_nhds (by simpa only [sub_self,norm_zero] using hd))
  have hSource:∀ᶠ z:(ℝ×(ℝ×ℝ))×P in 𝓝 z₀,j z.2∈(e x).source:=
    (hb.comp continuous_snd).continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds hs)
  have hJoint:=H.other_end_actual_the_physical_two_stage_tube_is_jointly_continuous_at_each_axis_point_even_for_rough_incoming_frame_labels γ hb L W E hW hPair hSc hState x
  have hW₀:∀ᶠ z:(ℝ×(ℝ×ℝ))×P in 𝓝 z₀,Ψ z.2 (V z)∈W₀ x:=by
    have hxEq:Ψ x (V z₀)=j x:=hJoint.2
    have hin:Ψ x (V z₀)∈interior (W₀ x):=(congrArg (fun q:M => q∈interior (W₀ x)) hxEq).mpr (hI x)
    have hNear:=hJoint.1.preimage_mem_nhds (isOpen_interior.mem_nhds hin)
    filter_upwards [hNear] with z h using (show Ψ z.2 (V z)∈W₀ x from interior_subset h)
  refine ⟨a,c,ha,hc,?_⟩
  filter_upwards [hRoom,hBNear,hClose,hSource,hW₀] with z hz hB he hS hOut
  have hZ:ContDiffAt ℝ ∞ (Z x z.2) 0:=H.other_end_actual_owned_real_generator_and_both_screen_slots_are_jointly_smooth_in_original_time_on_each_true_chart (γ z.2) (hγ z.2) L (E z.2) lam p 0 hS (hDyn z.2 p)
  have hR:=H.other_end_actual_every_physical_launch_in_the_true_marked_chart_room_has_its_C2_tube_and_its_own_source_neighborhood p (γ z.2) (hγ z.2) L W (E z.2) (V z) hS hz hB (hZ.of_le (by simp))
  have hJ:=H.other_end_actual_arbitrary_displaced_marked_orbit_column_agrees_with_the_original_full_tube_differential_on_its_source p (γ z.2) (hγ z.2) L W (E z.2) (V z) hS (hDyn z.2 p 0 hS).1 (hB.differentiableAt (by norm_num))
  refine ⟨⟨hOut,hR⟩,?_⟩
  intro v hv
  change a≤‖fderiv ℝ ((e x) ∘ Ψ z.2) (V z) v‖ ∧ ‖fderiv ℝ ((e x) ∘ Ψ z.2) (V z) v‖≤c
  rw [hJ.fderiv]
  exact hBox (I x z) he v hv

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_compact_genuine_four_column_tube_atlas_owns_closed_physical_buffers_in_its_own_charts_with_both_uniform_prices
