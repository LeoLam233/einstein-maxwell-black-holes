import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_COVECTOR_WRITTEN_READ_R3
import TOD6_OTHER_END_ACTUAL_THE_FIRST_NATIVE_LINEAR_SCREEN_DISK_AND_ITS_TWO_GENUINE_MANIFOLD_SPATIAL_COLUMNS_HAVE_FULL_SMOOTH_JOINT_CHART_JETS_IN_THE_CARRIED_INCOMING_FRAME_STATE_R2
import TOD6_OTHER_END_ACTUAL_THE_GENUINE_FIRST_EXPONENTIAL_AND_ITS_OWN_PARALLEL_NULL_INITIAL_VELOCITY_HAVE_A_JOINTLY_SMOOTH_ORIGINAL_CHART_READING_TO_EVERY_ORDER_AT_ONCE
import TOD6_OTHER_END_ACTUAL_THE_GENUINE_NONORTHOGONAL_PHYSICAL_TRANSVERSE_HAS_A_SMOOTH_LOCAL_CHART_READING_FROM_ITS_TRUE_METRIC_AND_FOUR_NATIVE_SLOTS_AT_EACH_ACTUAL_DISK_EVENT_R2
import TOD6_OTHER_END_ACTUAL_A_TRUE_SECOND_EXPONENTIAL_FROM_THE_MOVING_FIRST_SCREEN_BASE_AND_ITS_PHYSICAL_TRANSVERSE_HAS_A_SMOOTH_GENUINE_LOCAL_CHART_GERM_WITH_ACTUAL_SOURCES_FOR_BOTH_LAUNCHES_R3
import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_ZERO_DISPLACEMENT_RADIAL_TRANSPORT_FIXES_THE_GENERATOR_AND_THE_COMPLETE_ORIGINAL_PHYSICAL_PHASE
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_FIRST_SCREEN_DISK_AT_ZERO_HAS_EXACT_PHYSICAL_DERIVATIVES_EQUAL_TO_ITS_TWO_ORIGINAL_SCREEN_VECTORS_R5
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Genuine double exponential on the original metric. The two spatial
arguments in N are the actual manifold derivatives of the first disk.
Source and smoothness refer to the chart at the same incoming phase. -/
theorem ClassificationInput.other_end_actual_native_two_stage_tube_of_the_real_incoming_frame_owns_its_full_smooth_joint_germ
    (H:ClassificationInput (M:=M) (S:=S)) {P Q:Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] (b:P→M) (D:P→Q→L[ℝ]SpaceTimeModel)
    (k:(t:P)→TVec (b t)) (W:(q:M)→TVec q) (e₁ e₂:Q) (x:P) (j:M)
    (hx:b x∈(extChartAt STModel j).source) (hb:ContinuousAt b x)
    (hB:ContDiffAt ℝ ∞ (fun t:P => (extChartAt STModel j) (b t)) x)
    (hD:ContDiffAt ℝ ∞ (fun t:P => (chartForward j (b t)).comp (D t)) x)
    (hk:ContDiffAt ℝ ∞ (fun t:P => chartForward j (b t) (k t)) x)
    (hW:∀ y∈(extChartAt STModel j).target,ContDiffAt ℝ ∞ (writtenTime W j) y)
    (hPair:H.g (b x) (k x) (W (b x))≠0) (hGram:horizonScreenGramDet (H.g (b x)) (D x e₁) (D x e₂)≠0) :
    let F:=fun (w:Q) (y:P) => H.actualExpBase (b y,D y w)
    let K:=fun r:Q×P => (H.generatorActualTransportEnd ((b r.2,D r.2 r.1),k r.2)).2
    let X:=fun (r:Q×P) (d:Q) => mfderiv 𝓘(ℝ,Q) STModel (fun w:Q => F w r.2) r.1 d
    let N:=fun r:Q×P => H.originalHorizonPhysicalTransverse (F r.1 r.2) (K r) (X r e₁) (X r e₂) (W (F r.1 r.2))
    let Ψ:=fun v:ℝ×(Q×P) => H.actualExpBase (F v.2.1 v.2.2,v.1 • N v.2)
    let e:=extChartAt STModel j
    let z:Q×P:=(0,x)
    Ψ (0,z)=b x ∧ (∀ᶠ v:ℝ×(Q×P) in 𝓝 (0,z),F v.2.1 v.2.2∈e.source ∧ Ψ v∈e.source) ∧
      ContDiffAt ℝ ∞ (fun v:ℝ×(Q×P) => e (Ψ v)) (0,z) ∧
      ContDiffAt ℝ ∞ (fun v:Q×P => chartForward j (F v.1 v.2) (N v)) z := by
  dsimp only
  let e:=extChartAt STModel j
  let z:Q×P:=(0,x)
  let b':=fun r:Q×P => b r.2
  let u:=fun r:Q×P => D r.2 r.1
  let F:=fun (w:Q) (y:P) => H.actualExpBase (b y,D y w)
  let F':=fun r:Q×P => F r.1 r.2
  let K:=fun r:Q×P => (H.generatorActualTransportEnd ((b r.2,D r.2 r.1),k r.2)).2
  let X:=fun (r:Q×P) (d:Q) => mfderiv 𝓘(ℝ,Q) STModel (fun w:Q => F w r.2) r.1 d
  let N:=fun r:Q×P => H.originalHorizonPhysicalTransverse (F' r) (K r) (X r e₁) (X r e₂) (W (F' r))
  have hb' : ContinuousAt b' z := hb.comp (f:=Prod.snd) continuous_snd.continuousAt
  obtain ⟨A,hS⟩:=actualChartIVP_exists_smooth H.g H.g_smooth H.lorentz j e.target (isOpen_extChartAt_target j) (Subset.refl _) (e (b x)) (e.map_source hx)
  have h0 : phaseIn j (b x,D x 0)∈A.domain := by
    change (e (b x),chartForward j (b x) (D x 0))∈A.domain
    have hu : chartForward j (b x) (D x 0)=0 :=
      (congrArg (fun w:SpaceTimeModel => chartForward j (b x) w) (D x).map_zero).trans (chartForward j (b x)).map_zero
    exact (congrArg (fun w:SpaceTimeModel => (e (b x),w)∈A.domain) hu).mpr A.domain_mem
  obtain ⟨hSrc,hF,hX⟩:=H.other_end_actual_original_linear_screen_and_native_mfderivatives_are_jointly_smooth_in_the_ambient_frame_coordinates b D x 0 j hx hb hB hD A hS h0
  have hFC : ContinuousAt F' z := (H.other_end_actual_screen_spatial_mfderivatives_are_continuous_over_an_arbitrary_native_topological_frame_family b D x 0 j hx hb hD.continuousAt A h0).1
  have hU : ContDiffAt ℝ ∞ (fun r:Q×P => chartForward j (b' r) (u r)) z :=
    (hD.comp (f:=Prod.snd) z contDiffAt_snd).clm_apply contDiffAt_fst
  have hK:= (H.other_end_actual_moving_physical_base_and_radially_parallel_generator_have_an_infinite_order_native_chart_germ
    b' u (fun r:Q×P => k r.2) z j hx hb' (D x).map_zero (hB.comp (f:=Prod.snd) z contDiffAt_snd) hU (hk.comp (f:=Prod.snd) z contDiffAt_snd)).2.snd
  obtain ⟨hF₀,_,hX₀⟩:=H.other_end_actual_linear_original_screen_exponential_at_zero_has_its_full_untwisted_physical_mfderivative (b x) (D x)
  have hCenter : F' z=b x := hF₀
  have hK₀ : K z=k x := by
    change (H.generatorActualTransportEnd ((b x,D x 0),k x)).2=k x
    rw [(D x).map_zero,H.other_end_actual_original_zero_displacement_radial_transport_fixes_the_entire_true_frame]
  have hFsrc : F' z∈e.source := hSrc.self_of_nhds
  have hW' : ContDiffAt ℝ ∞ (fun r:Q×P => chartForward j (F' r) (W (F' r))) z := by
    apply ((hW _ (e.map_source hFsrc)).comp (f:=fun r:Q×P => e (F' r)) z hF).congr_of_eventuallyEq
    exact hSrc.mono (fun r hr => (horizon_frame_written_generator_physical_read W j (F' r) hr).symm)
  have hPair' : H.g (F' z) (K z) (W (F' z))≠0 := by
    rw [hK₀,hCenter]
    exact hPair
  have hGram' : horizonScreenGramDet (H.g (F' z)) (X z e₁) (X z e₂)≠0 := by
    have hh (d:Q) : X z d=D x d := hX₀ d
    rw [hh,hh,hCenter]
    exact hGram
  have hN : ContDiffAt ℝ ∞ (fun r:Q×P => chartForward j (F' r) (N r)) z :=
    H.other_end_actual_canonical_physical_past_transverse_is_jointly_smooth_in_its_native_slots F' K (fun r => X r e₁) (fun r => X r e₂)
      (fun r => W (F' r)) z j hFC hFsrc hF hK (hX e₁) (hX e₂) hW' hPair' hGram'
  obtain ⟨hRest,hRooms,hTwo⟩:=H.other_end_actual_the_true_exponential_from_a_moving_screen_and_its_actual_transverse_is_smooth_at_zero_height F' N z j hFsrc hFC hF hN
  exact ⟨hRest.trans hCenter,hRooms,hTwo,hN⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_native_two_stage_tube_of_the_real_incoming_frame_owns_its_full_smooth_joint_germ
