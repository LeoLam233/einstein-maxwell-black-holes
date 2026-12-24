import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_TWO_SCREEN_FRAME_FIBER_WITH_ITS_OWN_PHYSICAL_BASE_AND_TWO_HONEST_TANGENT_PHASES_IS_A_COMPACT_IMAGE_OF_ALL_WRITTEN_FRAMES_R4
import TOD6_OTHER_END_ACTUAL_A_FULL_ORIGINAL_COMPACT_MARKED_SCREEN_BUNDLE_IS_RECOVERED_FROM_ITS_FINITE_ACTUAL_CLOSED_CHART_RESTRICTIONS_R2
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Starting with the compact genuine marked phase set, build
all actual oriented screen *pairs* at all of its events. The base
generator is read from the very same phase; two phases over a common
event are not identified and no global trivialization is assumed. -/
theorem ClassificationInput.other_end_actual_compact_marked_null_phases_carry_the_complete_physical_two_screen_bundle
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P] [T2Space P] [CompactSpace P]
    (φ:P→OriginalHorizonPhase M) (hφ:Continuous φ) (W:(q:M)→TVec q)
    (hW:∀ p:M,∀ x∈(extChartAt STModel p).target,ContDiffAt ℝ ∞ (writtenTime W p) x)
    (hn:∀ y:P,H.g (φ y).raw.1 (φ y).raw.2 (φ y).raw.2=0)
    (hd:∀ y:P,H.g (φ y).raw.1 (W (φ y).raw.1) (φ y).raw.2≠0) :
    let F:=fun y:P => H.originalMarkedTwoScreenFiber (φ y).raw.1 (φ y).raw.2 (W (φ y).raw.1)
    IsCompact {z:P×(OriginalHorizonPhase M×OriginalHorizonPhase M) | z.2∈F z.1} ∧ ∀ y:P,(F y).Nonempty := by
  let base:=fun y:P => (φ y).raw.1
  let k:=fun y:P => (φ y).raw.2
  let F:=fun y:P => H.originalMarkedTwoScreenFiber (base y) (k y) (W (base y))
  let U:=fun x:P => base ⁻¹' (extChartAt STModel (base x)).source
  have hb : Continuous base := original_horizon_phase_base_continuous.comp hφ
  have hU (x:P) : U x∈𝓝 x := ((isOpen_extChartAt_source (base x)).preimage hb).mem_nhds (mem_extChartAt_source (base x))
  have hKC (p:M) (y:P) (hy:base y∈(extChartAt STModel p).source) :
      ContinuousAt (fun x:P => chartForward p (base x) (k x)) y := by
    exact (H.original_horizon_phase_chart_read_continuousAt p (φ y) hy).snd.comp (f:=φ) hφ.continuousAt
  have hWC (p:M) (y:P) (hy:base y∈(extChartAt STModel p).source) :
      ContinuousAt (fun x:P => chartForward p (base x) (W (base x))) y := by
    let e:=extChartAt STModel p
    have hEC : ContinuousAt (fun t:P => e (base t)) y := ((continuousOn_extChartAt p).continuousAt
      ((isOpen_extChartAt_source p).mem_nhds hy)).comp (f:=base) hb.continuousAt
    apply ((hW p _ (e.map_source hy)).continuousAt.comp (f:=fun t:P => e (base t)) hEC).congr_of_eventuallyEq
    filter_upwards [hb.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds hy)] with t ht
    change chartForward p (base t) (W (base t))=chartForward p (e.symm (e (base t))) (W (e.symm (e (base t))))
    rw [e.left_inv ht]
  constructor
  · apply other_end_actual_compact_per_chart_fiber_carriers_give_the_entire_native_compact_frame_carrier F U hU
    intro x C₀ _ hc hSub
    let _ : CompactSpace C₀ := isCompact_iff_compactSpace.mp hc
    let p:=base x
    let b:=fun y:C₀ => base y.val
    let k':=fun y:C₀ => k y.val
    let W':=fun y:C₀ => W (b y)
    have hp (y:C₀) : b y∈(extChartAt STModel p).source := hSub y.property
    have hk' : Continuous (fun y:C₀ => chartForward p (b y) (k' y)) := continuous_iff_continuousAt.mpr
      (fun y => (hKC p y.val (hp y)).comp (f:=Subtype.val) continuous_subtype_val.continuousAt)
    have hW' : Continuous (fun y:C₀ => chartForward p (b y) (W' y)) := continuous_iff_continuousAt.mpr
      (fun y => (hWC p y.val (hp y)).comp (f:=Subtype.val) continuous_subtype_val.continuousAt)
    exact (H.other_end_actual_the_whole_original_pair_of_physical_marked_screen_vectors_is_a_compact_chart_image
      p b (hb.comp continuous_subtype_val) hp k' W' hk' hW' (fun y => hn y.val) (fun y => hd y.val)).1
  · intro y
    let b:=fun _:Unit => base y
    let k':=fun _:Unit => k y
    let W':=fun _:Unit => W (base y)
    have hu : Continuous (fun t:Unit => chartForward (base y) (b t) (k' t)) :=
      (continuous_const : Continuous (fun _:Unit => chartForward (base y) (base y) (k y)))
    have hw : Continuous (fun t:Unit => chartForward (base y) (b t) (W' t)) :=
      (continuous_const : Continuous (fun _:Unit => chartForward (base y) (base y) (W (base y))))
    exact (H.other_end_actual_the_whole_original_pair_of_physical_marked_screen_vectors_is_a_compact_chart_image
      (base y) b continuous_const (fun _ => mem_extChartAt_source _) k' W' hu hw
      (fun _ => hn y) (fun _ => hd y)).2 ()

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_compact_marked_null_phases_carry_the_complete_physical_two_screen_bundle
