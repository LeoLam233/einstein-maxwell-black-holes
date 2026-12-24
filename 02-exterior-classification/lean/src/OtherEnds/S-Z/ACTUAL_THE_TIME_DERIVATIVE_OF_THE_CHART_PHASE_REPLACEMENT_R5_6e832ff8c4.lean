import TOD6_OTHER_END_ACTUAL_THE_GENUINE_COVARIANT_EQUATION_OF_THE_ORIGINAL_INCOMING_SCREEN_FRAME_AND_ITS_FULL_LAUNCH_GERM_SURVIVE_THE_AFFINE_HORIZON_NORMALIZATION_R3
import TOD6_OTHER_END_ACTUAL_ONE_ORIGINAL_AUGMENTED_AFFINE_LAUNCH_IDENTITY_IDENTIFIES_ALL_THREE_NATIVE_INITIAL_SLOTS_AND_EVERY_ADMITTED_PHYSICAL_TARGET_LIES_IN_ITS_ACTUAL_CHART_R2
import TOD6_OTHER_END_ACTUAL_AN_EXACT_WRITTEN_FIRST_DERIVATIVE_AND_THE_ACTUAL_TARGET_GERM_DETERMINE_THE_PHYSICAL_MANIFOLD_DERIVATIVE_WITHOUT_AN_EXTRA_SMOOTHNESS_PREMISE_R2
import TOD6_OTHER_END_ACTUAL_REAL_PHYSICAL_SCALING_OF_THE_ORIGINAL_SCREEN_VELOCITY_COMMUTES_WITH_AFFINE_NORMALIZATION_AND_PRESERVES_THE_INITIAL_GENERATOR_R2
import TOD6_OTHER_END_ACTUAL_A_TRUE_ORIGINAL_SCREEN_FRAME_CLOCK_LAW_PAYS_THE_PHYSICAL_LAUNCH_VARIATION_WITHOUT_SUPPLYING_ANY_JACOBI_DERIVATIVE_R2
open Set Filter Function MeasureTheory Metric
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 2000000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
/-- The longitudinal derivative compares the native physical map
s ↦ Exp_{γ(s)}(aU(s)+bV(s)) with the physical K transported along
exactly that same radial geodesic. A fake affine launch or numerical
normalization factor is not a datum. -/
theorem ClassificationInput.other_end_actual_native_screen_clock_is_the_genuine_manifold_derivative_against_its_own_transported_K
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (o x:SpaceTimeModel) (L:SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (γ:ℝ→M) (hγ:ContinuousAt γ 0) (U V:(s:ℝ)→TVec (γ s)) (k:TVec (γ 0)) (a b:ℝ)
    (d₁ d₂:SpaceTimeModel) (κ₁ κ₂:ℝ) (c:ℝ→GeodesicState) (Z:ℝ→SpaceTimeModel) :
    let e:=extChartAt STModel p
    let G₀:=coordTensor H.g p
    let G:=nullFluxBoxMetric G₀ o L
    let O:=(fun w:SpaceTimeModel => o+L w) ⁻¹' e.target
    let v:=chartForward p (γ 0) k
    let u:=fun s:ℝ => chartForward p (γ s) (U s)
    let w:=fun s:ℝ => chartForward p (γ s) (V s)
    let σ:=fun s:ℝ => (γ s,a • U s+b • V s)
    let F:=fun s:ℝ => H.actualExpBase (σ s)
    let K:=(H.generatorActualTransportEnd (σ 0,k)).2
    ∀ A:ActualChartIVP G O x,c 0∈A.domain → TrueGeodesicArc G O c (Icc (0:ℝ) 1) →
    ParallelAlong G c Z → Z 0≠0 →
    generatorTransportOut p (horizonActualAffinePhase o L (c 0),L (Z 0))=(σ 0,k) →
    (∀ t∈Icc (0:ℝ) 1,∃ d:ℝ,-chartR G (c t).1 (Z t) (c t).2 (c t).2=d • Z t) →
    HasDerivAt (fun s => e (γ s)) v 0 → HasDerivAt u d₁ 0 → HasDerivAt w d₂ 0 →
    d₁+chartGamma G₀ (e (γ 0)) v (u 0)=κ₁ • v → d₂+chartGamma G₀ (e (γ 0)) v (w 0)=κ₂ • v →
    MDifferentiableAt RModel STModel F 0 ∧ ∃ α:ℝ,mfderiv RModel STModel F 0 (1:ℝ)=α • K := by
  dsimp only
  intro A hA hc hZ hZ₀ hLaunch hR hBase hU hV hLawU hLawV
  let e:=extChartAt STModel p
  let u:=fun s:ℝ => chartForward p (γ s) (U s)
  let w:=fun s:ℝ => chartForward p (γ s) (V s)
  let v:=chartForward p (γ 0) k
  let Y:=fun s:ℝ => L.symm (e (γ s)-o)
  let U':=fun s:ℝ => L.symm (u s)
  let V':=fun s:ℝ => L.symm (w s)
  let l:=fun s:ℝ => (Y s,a • U' s+b • V' s)
  let σ:=fun s:ℝ => (γ s,a • U s+b • V s)
  let F:=fun s:ℝ => H.actualExpBase (σ s)
  let K:=(H.generatorActualTransportEnd (σ 0,k)).2
  obtain ⟨hp,h₁,h₂,hZread⟩ := other_end_actual_original_augmented_launch_fixes_the_true_affine_position_direction_and_generator
    p o L (c 0) (Z 0) (γ 0) (a • U 0+b • V 0) k (hc 0 ⟨le_rfl,zero_le_one⟩).1 hLaunch
  have hC₀ : c 0=l 0 := by
    apply Prod.ext h₁
    change (c 0).2=a • L.symm (u 0)+b • L.symm (w 0)
    rw [h₂];simp only [u,w,map_smul,map_add]
  obtain ⟨hY,hU',hDU⟩:=H.other_end_actual_original_frame_clock_and_radical_covariant_law_are_read_exactly_in_the_selected_affine_horizon_room
    p o L γ U k d₁ κ₁ hp hBase hU hLawU
  obtain ⟨_,hV',hDV⟩:=H.other_end_actual_original_frame_clock_and_radical_covariant_law_are_read_exactly_in_the_selected_affine_horizon_room
    p o L γ V k d₂ κ₂ hp hBase hV hLawV
  rw [←hZread] at hY hDU hDV
  have hDom : l 0∈A.domain := (congrArg (fun q:GeodesicState => q∈A.domain) hC₀).mp hA
  have hD:=H.other_end_actual_true_frame_clock_gives_physical_exp_derivative_from_its_original_screen_ODE
    p o x L A Y U' V' a b (L.symm d₁) (L.symm d₂) κ₁ κ₂ c Z hC₀ hDom
    hc hZ hZ₀ hR hY hU' hV' hDU hDV
  obtain ⟨α,hα⟩:=hD
  have hg : ∀ᶠ s in 𝓝 (0:ℝ),phaseOut p (horizonActualAffinePhase o L (l s))=σ s :=
    by
      filter_upwards [hγ.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds hp)] with s hs
      exact other_end_actual_normalized_moving_frame_launch_returns_its_own_two_physical_screen_vectors p o L (γ s) hs (U s) (V s) a b
  have hWritten : HasDerivAt (e ∘ F) (α • L (Z 1)) 0 := by
    apply hα.congr_of_eventuallyEq
    exact hg.mono (fun _ hs => congrArg (fun q:M×SpaceTimeModel => e (H.actualExpBase q)) hs.symm)
  have huC : ContinuousAt U' 0 := hU'.continuousAt
  have hvC : ContinuousAt V' 0 := hV'.continuousAt
  have hyC : ContinuousAt Y 0 := hY.continuousAt
  have hLoc : ContinuousAt l 0 := hyC.prodMk
    (((continuousAt_const : ContinuousAt (fun _:ℝ => a) 0).smul huC).add
      ((continuousAt_const : ContinuousAt (fun _:ℝ => b) 0).smul hvC))
  have hSrc : ∀ᶠ s in 𝓝 (0:ℝ),F s∈e.source := by
    filter_upwards [hg,hLoc.preimage_mem_nhds (A.domain_open.mem_nhds hDom)] with s hs ha
    change H.actualExpBase (σ s)∈e.source
    rw [←hs]
    exact H.other_end_actual_each_admitted_original_affine_screen_exponential_target_belongs_to_its_true_source p o x L A (l s) ha
  have hRead:=H.other_end_actual_native_physical_radial_disk_and_K_use_the_same_affine_flight_on_the_closed_segment
    p o L (γ 0) (a • U 0+b • V 0) k c Z hc hZ hLaunch 1 ⟨zero_le_one,le_rfl⟩
  let v₀:TVec (γ 0):=a • U 0+b • V 0
  let read:=fun v:TVec (γ 0) => L.symm (chartForward p (H.actualExpBase (γ 0,v)) (H.generatorActualTransportEnd ((γ 0,v),k)).2)
  have hScale : (1:ℝ) • v₀=v₀ := one_smul ℝ v₀
  have hK : Z 1=L.symm (chartForward p (F 0) K) :=
    hRead.2.trans (congrArg read hScale)
  obtain ⟨hDiff,β⟩:=other_end_actual_true_chart_target_germ_and_written_first_derivative_determine_the_physical_mfderivative
    F 0 p _ hSrc hWritten.hasFDerivAt
  have hChart : chartForward p (F 0) (mfderiv RModel STModel F 0 (1:ℝ))=chartForward p (F 0) (α • K) := by
    have hh : chartForward p (F 0) (mfderiv RModel STModel F 0 (1:ℝ))=α • L (Z 1) := by
      simpa only [ContinuousLinearMap.toSpanSingleton_apply,one_smul] using β (1:ℝ)
    rw [hK,L.apply_symm_apply] at hh
    exact hh.trans ((chartForward p (F 0)).map_smul α K).symm
  refine ⟨hDiff,α,?_⟩
  exact ((chartBackward_forward p (F 0) hSrc.self_of_nhds _).symm.trans (congrArg (chartBackward p (F 0)) hChart)).trans
    (chartBackward_forward p (F 0) hSrc.self_of_nhds _)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_native_screen_clock_is_the_genuine_manifold_derivative_against_its_own_transported_K
