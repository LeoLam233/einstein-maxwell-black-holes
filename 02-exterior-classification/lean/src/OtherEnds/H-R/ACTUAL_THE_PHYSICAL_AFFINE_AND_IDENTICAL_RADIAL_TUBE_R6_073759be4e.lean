import TOD6_OTHER_END_ACTUAL_THE_SAME_INTRINSIC_TUBE_SCALAR_OBEYS_THE_QUADRATIC_C30R_AFFINE_CANCELLATION_PRICE_WITH_ITS_GENUINE_POSITIVE_RADICAL_CLOCK_AND_ITS_OWN_BOUNDED_NONAFFINITY_ON_ONE_CLOSED_DISK_R4
import TOD6_OTHER_END_ACTUAL_THE_ENTIRE_INTRINSIC_FOUR_COLUMN_SPACETIME_METRIC_OF_THE_TRUE_TUBE_IS_PRESERVED_ON_THE_NO_SHIFTED_HEIGHT_OR_SCREEN_BY_A_PHYSICAL_ORIGINAL_TIME_RESTART
import TOD6_OTHER_END_ACTUAL_THE_GERMS_OF_TWO_TRUE_TUBES_THROUGH_AN_IDENTICAL_PHYSICAL_MARKED_STATE_AGREE_FOR_ALL_DISPLACEMENTS_IN_ONE_COMMON_TIME_NEIGHBORHOOD_WITHOUT_A_GLOBAL_CHOICE_OF_FRAME_FLOW_R2
import TOD6_OTHER_END_ACTUAL_THE_FIRST_EXPONENTIAL_DISK_CURVE_AND_ITS_PARALLEL_RADIAL_GENERATOR_RESTART_AT_THE_IDENTICAL_PHYSICAL_MARKED_STATE_FOR_EVERY_LAUNCH_WITH_ONE_TIME_GERM
import TOD6_OTHER_END_ACTUAL_THE_VELOCITY_OF_A_TRUE_PHYSICAL_CURVE_IS_UNCHANGED_BY_RESTARTING_ITS_GERM_AT_THE_SAME_EVENT_AND_A_NONZERO_NULL_CLOCK_PAYS_ITS_OWN_MANIFOLD_DIFFERENTIABILITY_R4
import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_ORDINARY_UNIT_FLOW_ITSELF_PAYS_ONE_FINITE_TUBE_ATLAS_AT_EVERY_REAL_TIME_WITH_THE_SAME_TRUE_OBSERVER_SCREEN_FRAMES_BOUNDED_CLOCK_AND_ACTUAL_FOUR_COLUMN_JACOBIAN_PRICES_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


def ClassificationInput.OwnsOriginalAllTimeAffineMetricCancellation
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} (γ:P→ℝ→M) (L W:(q:M)→TVec q)
    (E:P→Fin 2→ℝ→SpaceTimeModel) (σ:P→ℝ→P) (f:P→ℝ):Prop :=
  ∃ R C:ℝ,0<R ∧ 0≤C ∧ ∀ z:P,∀ s:ℝ,∀ a:ℝ×ℝ,‖a‖≤R →
    let B:=H.originalMarkedOrbitDisk (γ z) (E z) a
    let k:=H.originalMarkedOrbitRadial (γ z) L (E z) (a,s)
    let g:=H.g (B s) (H.timeDirection (B s))
    let α:=g (velocity B s)/g k
    let Ψ:=H.originalMarkedOrbitTube (γ z) L W (E z)
    let G:=fun r:ℝ => H.originalPhysicalLongitudinalSlot Ψ (r,(a,s))
    G 0=0 ∧ HasDerivAt G (-2*α*f (σ z s)) 0 ∧ ∀ r∈Icc (0:ℝ) R,|G r+2*α*f (σ z s)*r|≤C*r^2

theorem ClassificationInput.other_end_actual_the_same_original_clock_and_genuine_returned_frame_make_the_intrinsic_GSS_quadratic_cancellation_uniform_at_every_real_time
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} (γ:P→ℝ→M) (hγ:∀ z:P,Continuous (γ z)) (L W:(q:M)→TVec q)
    (E:P→Fin 2→ℝ→SpaceTimeModel) (σ:P→ℝ→P) (f:P→ℝ)
    (hR:∀ z:P,∀ s:ℝ,γ z s=γ (σ z s) 0 ∧ ∀ i:Fin 2,E z i s=E (σ z s) i 0)
    (hDyn:∀ z:P,∀ j:M,∀ s:ℝ,γ z s∈(extChartAt STModel j).source →
      let Z:=writtenOriginalMarkedFrame (γ z) L (E z) j
      let G:=originalMarkedFrameField (coordTensor H.g j) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) j)
      HasDerivAt Z (G (Z s)) s ∧ ContDiffAt ℝ ∞ G (Z s))
    (hA:H.OwnsActualAllTimeOriginalTubeAtlas γ L W E)
    (hC:H.OwnsOriginalPositiveClockThroughoutEveryRealTubeTime γ L E)
    (hQ:H.OwnsC30RIntrinsicQuadraticGSS γ L W E f):
    H.OwnsOriginalAllTimeAffineMetricCancellation γ L W E σ f:=by
  obtain ⟨I,δ,c₁,c₂,hδ,_,_,hAtlas⟩:=hA
  obtain ⟨η,hη,hClock⟩:=hC
  obtain ⟨ρ,C,hρ,hC',hQuadratic⟩:=hQ
  let μ:=min δ (min η ρ)
  let R:=μ/2
  have hμ:0<μ:=lt_min hδ (lt_min hη hρ)
  have hR':0<R:=half_pos hμ
  have hRμ:R<μ:=half_lt_self hμ
  have hRδ:R<δ:=hRμ.trans_le (min_le_left _ _)
  have hRη:R<η:=(hRμ.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hRρ:R<ρ:=(hRμ.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  refine ⟨R,C,hR',hC',?_⟩
  intro z s a ha
  dsimp only
  let y:=σ z s
  let j:=γ z s
  let Ψ:=H.originalMarkedOrbitTube (γ z) L W (E z)
  let Φ:=H.originalMarkedOrbitTube (γ y) L W (E y)
  let B:=H.originalMarkedOrbitDisk (γ z) (E z) a
  let B':=H.originalMarkedOrbitDisk (γ y) (E y) a
  let k:=H.originalMarkedOrbitRadial (γ z) L (E z) (a,s)
  let k':=H.originalMarkedOrbitRadial (γ y) L (E y) (a,0)
  let α:=H.g (B s) (H.timeDirection (B s)) (velocity B s)/H.g (B s) (H.timeDirection (B s)) k
  let β:=H.g (B' 0) (H.timeDirection (B' 0)) (velocity B' 0)/H.g (B' 0) (H.timeDirection (B' 0)) k'
  let g:=fun r:ℝ => H.originalPhysicalLongitudinalSlot Ψ (r,(a,s))
  let l:=fun r:ℝ => H.originalPhysicalLongitudinalSlot Φ (r,(a,0))
  have hTube:∀ᶠ t in 𝓝 (0:ℝ),∀ (h:ℝ) (u:ℝ×ℝ),Ψ (h,(u,s+t))=Φ (h,(u,t)):=by
    simpa only [zero_add] using H.other_end_actual_identical_original_marked_frames_give_one_physical_tube_germ_for_all_heights_and_all_screen_displacements
      j L W (γ z) (γ y) (hγ z) (hγ y) (E z) (E y) s 0 (hR z s).1 (hR z s).2 (mem_extChartAt_source _)
      (fun t ht => hDyn z j t ht) (fun t ht => (hDyn y j t ht).1)
  obtain ⟨hDisk,hBk⟩:=H.other_end_actual_two_matching_original_marked_states_give_identical_first_disk_curve_germs_and_the_same_radial_transport_at_the_return
    j L W (γ z) (γ y) (hγ z) (hγ y) (E z) (E y) s 0 (hR z s).1 (hR z s).2 (mem_extChartAt_source _)
    (fun t ht => hDyn z j t ht) (fun t ht => (hDyn y j t ht).1)
  have hRet:∀ᶠ t in 𝓝 (0:ℝ),B (s+t)=B' t:=by simpa only [zero_add] using hDisk.mono (fun _ H' => H' a)
  have hJ:(show SpaceTimeModel from velocity B s)=velocity B' 0:=(horizon_actual_own_curve_restart_by_translation_has_identical_physical_velocity_at_different_original_times B B' s hRet (hClock a (ha.trans_lt hRη) y 0).1).2
  have hB:B s=B' 0:=(hBk a).1
  have hK:k=k':=(hBk a).2
  have num:H.g (B s) (H.timeDirection (B s)) (velocity B s)=H.g (B' 0) (H.timeDirection (B' 0)) (velocity B' 0):=by
    rw [hB]
    exact congrArg (fun v:SpaceTimeModel => H.g (B' 0) (H.timeDirection (B' 0)) v) hJ
  have den:H.g (B s) (H.timeDirection (B s)) k=H.g (B' 0) (H.timeDirection (B' 0)) k':=by
    rw [hB]
    exact congrArg (fun v:SpaceTimeModel => H.g (B' 0) (H.timeDirection (B' 0)) v) hK
  have hc:α=β:=congrArg₂ (fun u v:ℝ => u/v) num den
  have hEq(r:ℝ)(hr:|r|<δ):g r=l r:=by
    have hN:‖((r,a):ℝ×(ℝ×ℝ))‖<δ:=by rw [Prod.norm_def,Real.norm_eq_abs];exact max_lt hr (ha.trans_lt hRδ)
    obtain ⟨i,_,hS,_⟩:=hAtlas (r,a) hN y 0
    exact H.other_end_actual_registration_at_the_same_original_mark_preserves_every_intrinsic_pair_of_physical_tube_columns (γ i 0) Ψ Φ s r a (0,(0,1)) (0,(0,1)) hTube hS.1 hS.2
  have h0:|(0:ℝ)|<δ:=by simpa only [abs_zero] using hδ
  have hG:g=ᶠ[𝓝 (0:ℝ)] l:=(continuous_id.continuousAt.abs.eventually (Iio_mem_nhds h0)).mono (fun r hr => hEq r hr)
  have hq:l 0=0 ∧ HasDerivAt l (-2*β*f y) 0 ∧ ∀ r∈Icc (0:ℝ) ρ,|l r+2*β*f y*r|≤C*r^2:=hQuadratic y a (ha.trans hRρ.le)
  change g 0=0 ∧ HasDerivAt g (-2*α*f y) 0 ∧ ∀ r∈Icc (0:ℝ) R,|g r+2*α*f y*r|≤C*r^2
  rw [hc]
  refine ⟨(hEq 0 h0).trans hq.1,hq.2.1.congr_of_eventuallyEq hG,?_⟩
  intro r hr
  have hD:|r|<δ:=by rw [abs_of_nonneg hr.1];exact hr.2.trans_lt hRδ
  rw [hEq r hD]
  exact hq.2.2 r ⟨hr.1,hr.2.trans hRρ.le⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_the_same_original_clock_and_genuine_returned_frame_make_the_intrinsic_GSS_quadratic_cancellation_uniform_at_every_real_time
