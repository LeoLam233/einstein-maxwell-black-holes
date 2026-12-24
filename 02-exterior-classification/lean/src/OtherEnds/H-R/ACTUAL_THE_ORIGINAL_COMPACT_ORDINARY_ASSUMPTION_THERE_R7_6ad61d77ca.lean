import TOD6_OTHER_END_ACTUAL_THE_REAL_RADIAL_FIRST_SCREEN_OF_A_COMPACT_VISIBLE_ORIGINAL_HORIZON_FAMILY_HAS_BOTH_ACTUAL_SPATIAL_DERIVATIVES_IN_ITS_OWN_TRANSPORTED_NULL_HYPERPLANE_ON_ONE_DISK_R6
import TOD6_OTHER_END_ACTUAL_THE_TRUE_RADIAL_PARALLEL_GENERATOR_OF_EVERY_ORIGINAL_COMPACT_INCOMING_SCREEN_STAYS_FUTURE_NULL_ON_ONE_COMMON_SMALL_DISK_IN_THE_SAME_SPACETIME_R6
import TOD6_OTHER_END_ACTUAL_THE_NATIVE_NONORTHOGONAL_FIRST_EXPONENTIAL_DISK_OF_A_COMPACT_SCREEN_FAMILY_SELECTS_THE_SAME_UNIQUE_PHYSICAL_PAST_NULL_TRANSVERSE_WITH_ANY_AUXILIARY_REFERENCE_R3
open Set Filter Function MeasureTheory Metric
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4600
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
attribute [local instance] actualPathCoverTopology
/-- The physical conditions for the transverse at every noncentral
disk point are now *paid*: exact null transport, future orientation,
the two genuine manifold derivatives and the positive Gram determinant. -/
theorem ClassificationInput.other_end_actual_all_noncentral_first_screen_points_have_the_unique_genuine_past_null_transverse
    (H:ClassificationInput (M:=M) (S:=S))
    {P:Type*} [TopologicalSpace P] [CompactSpace P]
    (b:P→M) (hb:Continuous b) (k U W:(y:P)→TVec (b y))
    (hH:∀ y, b y∈H.HplusClosed ∧ b y∈chronoFuture H.g H.timeDirection H.saturatedEnd)
    (hSlots:∀ y, H.g (b y) (k y) (k y)=0 ∧ H.g (b y) (k y) (H.timeDirection (b y))≠0 ∧
      H.g (b y) (k y) (U y)=0 ∧ H.g (b y) (k y) (W y)=0)
    (hRead:∀ y, ContinuousAt (fun t => chartForward (b y) (b t) (U t)) y ∧
      ContinuousAt (fun t => chartForward (b y) (b t) (W t)) y)
    (γ:P→ℝ→M) (hγ:∀ y, γ y 0=b y ∧ ContinuousAt (γ y) 0 ∧
      (∀ᶠ s in 𝓝 (0:ℝ), γ y s∈H.HplusClosed) ∧
      ∀ p:M, b y∈(extChartAt STModel p).source →
        HasDerivAt (fun s => (extChartAt STModel p) (γ y s)) (chartForward p (b y) (k y)) 0)
    (hF:∀ x:P,H.g (b x) (k x) (H.timeDirection (b x))<0)
    (hk:∀ x:P,ContinuousAt (fun y:P => chartForward (b x) (b y) (k y)) x)
    (hE:∀ x:P,H.g (b x) (U x) (U x)=1 ∧ H.g (b x) (W x) (W x)=1 ∧ H.g (b x) (U x) (W x)=0) :
    let F:=fun (a:ℝ×ℝ) (y:P) => H.actualExpBase (b y,a.1 • U y+a.2 • W y)
    let K:=fun (a:ℝ×ℝ) (y:P) => (H.generatorActualTransportEnd ((b y,a.1 • U y+a.2 • W y),k y)).2
    let X:=fun (a:ℝ×ℝ) (y:P) (d:ℝ×ℝ) => mfderiv 𝓘(ℝ,ℝ×ℝ) STModel (fun w => F w y) a d
    ∃ ε>0,∀ a:ℝ×ℝ,‖a‖<ε → ∀ y:P,
      let q:=F a y
      let v:=K a y
      let x:=X a y (1,0)
      let z:=X a y (0,1)
      let N:=H.originalHorizonPhysicalTransverse q v x z (H.timeDirection q)
      H.g q v v=0 ∧ H.g q v (H.timeDirection q)<0 ∧ (∀ d:ℝ×ℝ,H.g q v (X a y d)=0) ∧
      H.g q v N=1 ∧ H.g q x N=0 ∧ H.g q z N=0 ∧ H.g q N N=0 ∧ 0<H.g q N (H.timeDirection q) ∧
        (∀ n:TVec q,H.g q v n=1 → H.g q x n=0 → H.g q z n=0 → H.g q n n=0 → n=N) ∧
        ∀ R:TVec q,H.g q v R≠0 → H.originalHorizonPhysicalTransverse q v x z R=N := by
  let L₁:=ContinuousLinearMap.fst ℝ ℝ ℝ
  let L₂:=ContinuousLinearMap.snd ℝ ℝ ℝ
  let D:=fun y:P => L₁.smulRight (U y)+L₂.smulRight (W y)
  have hD (x:P) : ContinuousAt (fun y:P => (chartForward (b x) (b y)).comp (D y)) x := by
    let B₁:SpaceTimeModel→L[ℝ]((ℝ×ℝ)→L[ℝ]SpaceTimeModel):=ContinuousLinearMap.smulRightL ℝ (ℝ×ℝ) SpaceTimeModel L₁
    let B₂:SpaceTimeModel→L[ℝ]((ℝ×ℝ)→L[ℝ]SpaceTimeModel):=ContinuousLinearMap.smulRightL ℝ (ℝ×ℝ) SpaceTimeModel L₂
    have hU:=B₁.continuous.continuousAt.comp (f:=fun y:P => chartForward (b x) (b y) (U y)) (hRead x).1
    have hW:=B₂.continuous.continuousAt.comp (f:=fun y:P => chartForward (b x) (b y) (W y)) (hRead x).2
    apply (hU.add hW).congr_of_eventuallyEq
    filter_upwards [] with y
    apply ContinuousLinearMap.ext
    intro w
    change chartForward (b x) (b y) (w.1 • U y+w.2 • W y)=w.1 • chartForward (b x) (b y) (U y)+w.2 • chartForward (b x) (b y) (W y)
    rw [(chartForward (b x) (b y)).map_add,(chartForward (b x) (b y)).map_smul,(chartForward (b x) (b y)).map_smul]
  have hE0 (y:P) : H.g (b y) (D y (1,0)) (D y (1,0))=1 ∧ H.g (b y) (D y (0,1)) (D y (0,1))=1 ∧ H.g (b y) (D y (1,0)) (D y (0,1))=0 := by
    have h₁ : D y (1,0)=U y := by change (1:ℝ) • U y+(0:ℝ) • W y=U y; rw [one_smul,zero_smul,add_zero]
    have h₂ : D y (0,1)=W y := by change (0:ℝ) • U y+(1:ℝ) • W y=W y; rw [zero_smul,one_smul,zero_add]
    rw [h₁,h₂]
    exact hE y
  obtain ⟨r,hr,hR⟩:=H.other_end_actual_a_single_disk_keeps_the_real_native_radial_parallel_generator_future_null_over_every_compact_marked_incoming_frame
    b D k hb hD hk (fun y => (hSlots y).1) hF
  obtain ⟨s,hs,hS⟩:=H.other_end_actual_original_compact_first_screens_pair_to_zero_with_their_own_physical_radial_K_on_a_common_disk b hb k U W hH hSlots hRead γ hγ
  obtain ⟨t,ht,hT⟩:=H.other_end_actual_same_compact_physical_first_gram_gives_the_unique_past_normal_of_its_actual_radial_phase
    b D (1,0) (0,1) hb hD hE0 k
  refine ⟨min r (min s t),lt_min hr (lt_min hs ht),?_⟩
  intro a ha y
  have hh:=hR a (ha.trans_le (min_le_left ..)) y
  have hv:= (hS a (ha.trans_le ((min_le_right r _).trans (min_le_left s t))) y).2
  exact ⟨hh.2.1,hh.2.2,hv,hT a (ha.trans_le ((min_le_right r _).trans (min_le_right s t))) y hh.2.1 (hv (1,0)) (hv (0,1)) hh.2.2⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_all_noncentral_first_screen_points_have_the_unique_genuine_past_null_transverse
