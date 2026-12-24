import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_CANONICAL_FOUR_INPUT_NULL_NORMAL_IS_AS_SMOOTH_AS_ITS_PHYSICAL_SCREEN_FIELDS_IN_EVERY_ORIGINAL_CHART_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_COMPACT_COMMON_LAUNCH_RADIUS_R2
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


/-- Physically read a scalar along moving events without postulating
continuous components of g in unrelated trivializations. -/
theorem ClassificationInput.other_end_actual_pairing_of_two_moving_native_vectors_is_continuous_in_one_actual_chart
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P]
    (b:P→M) (V W:(u:P)→TVec (b u)) (x:P) (p:M) (hp:b x∈(extChartAt STModel p).source)
    (hb:ContinuousAt b x) (hV:ContinuousAt (fun y => chartForward p (b y) (V y)) x)
    (hW:ContinuousAt (fun y => chartForward p (b y) (W y)) x) :
    ContinuousAt (fun y => H.g (b y) (V y) (W y)) x := by
  let e:=extChartAt STModel p
  let B:=chartB (coordTensor H.g p)
  have hE : ContinuousAt (fun y => e (b y)) x := ((continuousOn_extChartAt p).continuousAt
    ((isOpen_extChartAt_source p).mem_nhds hp)).comp hb
  have hM : ContinuousAt B (e (b x)) := ((actualChartB_smooth H.g H.g_smooth p).contDiffAt
    ((isOpen_extChartAt_target p).mem_nhds (e.map_source hp))).continuousAt
  have hB : ContinuousAt (fun y:P => B (e (b y))) x :=
    hM.comp (f:=fun y:P => e (b y)) hE
  apply ((hB.clm_apply hV).clm_apply hW).congr_of_eventuallyEq
  filter_upwards [hb.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds hp)] with y hy
  dsimp only [B,e]
  rw [chartB_read_at_source H.g p (b y) hy,chartBackward_forward p (b y) hy (V y),chartBackward_forward p (b y) hy (W y)]

/-- Uniform clock control from the actual physical observer quotient,
not from a separate continuous scalar. Only local readings at the
compact central family and the true local radical property are needed. -/
theorem ClassificationInput.other_end_actual_original_radial_screen_clock_coefficient_is_measured_by_the_same_physical_observer_on_one_common_disk
    (H:ClassificationInput (M:=M) (S:=S)) {P E:Type*} [TopologicalSpace P] [CompactSpace P] [NormedAddCommGroup E]
    (b:E×P→M) (K J W:(q:E×P)→TVec (b q))
    (hRead:∀ x:P,let q:E×P:=(0,x)
      let p:=b q
      ContinuousAt b q ∧ ContinuousAt (fun y => chartForward p (b y) (K y)) q ∧
      ContinuousAt (fun y => chartForward p (b y) (J y)) q ∧
      ContinuousAt (fun y => chartForward p (b y) (W y)) q)
    (h₀:∀ x:P,J (0,x)=K (0,x) ∧ H.g (b (0,x)) (W (0,x)) (K (0,x))≠0)
    (hRad:∀ x:P,∀ᶠ y in 𝓝 ((0:E),x),∃ d:ℝ,J y=d • K y) :
    let D:=fun y:E×P => H.g (b y) (W y) (K y)
    let a:=fun y:E×P => H.g (b y) (W y) (J y)/D y
    ∃ ε>0,∀ v:E,‖v‖<ε → ∀ x:P,D (v,x)≠0 ∧ 1/2<a (v,x) ∧ a (v,x)<2 ∧ J (v,x)=a (v,x) • K (v,x) := by
  dsimp only
  let D:=fun y:E×P => H.g (b y) (W y) (K y)
  let N:=fun y:E×P => H.g (b y) (W y) (J y)
  let a:=fun y:E×P => N y/D y
  let U: Set (E×P):={y | D y≠0 ∧ 1/2<a y ∧ a y<2 ∧ J y=a y • K y}
  have hInt (x:P) : ((0:E),x)∈interior U := by
    let q:E×P:=(0,x)
    let p:=b q
    obtain ⟨hb,hK,hJ,hW⟩ := hRead x
    have hp : b q∈(extChartAt STModel p).source := mem_extChartAt_source p
    have hD : ContinuousAt D q := H.other_end_actual_pairing_of_two_moving_native_vectors_is_continuous_in_one_actual_chart b W K q p hp hb hW hK
    have hN : ContinuousAt N q := H.other_end_actual_pairing_of_two_moving_native_vectors_is_continuous_in_one_actual_chart b W J q p hp hb hW hJ
    have hn : D q≠0 := (h₀ x).2
    have hA : ContinuousAt a q := hN.div hD hn
    have hA₀ : a q=1 := by
      change H.g (b q) (W q) (J q)/D q=1
      rw [(h₀ x).1]
      exact div_self hn
    have hnear : ∀ᶠ y in 𝓝 q, a y∈Ioo ((1:ℝ)/2) 2 :=
      hA.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by rw [hA₀];constructor <;> norm_num))
    have hClosed : IsClosed ({0}:Set ℝ) := isClosed_singleton
    have hNZ : ∀ᶠ y in 𝓝 q,D y≠0 := hD.preimage_mem_nhds (hClosed.isOpen_compl.mem_nhds hn)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hNZ,hnear,hRad x] with y hy hi hline
    obtain ⟨d,he⟩ := hline
    have heq : a y=d := by
      apply (div_eq_iff hy).mpr
      change H.g (b y) (W y) (J y)=d * H.g (b y) (W y) (K y)
      rw [he,map_smul,smul_eq_mul]
    exact ⟨hy,hi.1,hi.2,heq.symm ▸ he⟩
  obtain ⟨ε,hε,h⟩ := horizon_generator_compact_frame_common_open_radius (interior U) isOpen_interior hInt
  have hInc : interior U ⊆ U := interior_subset
  exact ⟨ε,hε,fun v hv x => hInc (h v hv x)⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_pairing_of_two_moving_native_vectors_is_continuous_in_one_actual_chart
#print axioms EMClassification.ClassificationInput.other_end_actual_original_radial_screen_clock_coefficient_is_measured_by_the_same_physical_observer_on_one_common_disk
