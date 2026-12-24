import TOD6_OTHER_END_ACTUAL_THE_PHYSICAL_TEST_OBSERVER_OF_THE_TRUE_COMPACT_FRAME_FAMILY_REMAINS_NONORTHOGONAL_TO_THE_REAL_PARALLEL_RADIAL_NULL_ON_A_SHARED_DISK_WITHOUT_GLOBAL_TIMELIKENESS_R2
import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_COMPACT_ORDINARY_FAMILY_SUPPLIES_ITS_OWN_UNIQUE_PAST_TRANSVERSE_AT_EVERY_DISPLACED_NATIVE_FIRST_DISK_POINT_WITHOUT_ANY_NULL_OR_ORTHOGONALITY_ASSUMPTION_THERE_R7
import TOD6_OTHER_END_ACTUAL_THE_TRUE_TIME_COLUMN_OF_THE_ORIGINAL_COMPACT_FRAMED_HORIZON_DISK_HAS_ONE_POSITIVE_COEFFICIENT_BETWEEN_ONE_HALF_AND_TWO_PAID_BY_THE_MARKED_ODE_R8
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1950000
set_option maxRecDepth 4500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable [MeasurableSpace M] [BorelSpace M]

/-- No price, initial clock or time-column continuity is postulated.
All are recovered on one true disk from the physical initial states and
their own complete observer-normalized, marked equations. -/
def ClassificationInput.OwnsTrueOriginalZeroDiskTransverse
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} (γ:P→ℝ→M)
    (L W:(q:M)→TVec q) (E:P→Fin 2→ℝ→SpaceTimeModel) : Prop :=
  ∃ δ>0,∀ a:ℝ×ℝ,‖a‖<δ → ∀ y:P,
    let q:=H.originalMarkedOrbitDisk (γ y) (E y) a 0
    let k:=H.originalMarkedOrbitRadial (γ y) L (E y) (a,0)
    let N:=H.originalMarkedOrbitTransverse (γ y) L W (E y) (a,0)
    let X:=mfderiv 𝓘(ℝ,ℝ×ℝ) STModel (fun b:ℝ×ℝ => H.originalMarkedOrbitDisk (γ y) (E y) b 0) a
    H.g q k k=0 ∧ H.g q k (H.timeDirection q)<0 ∧ (∀ d:ℝ×ℝ,H.g q k (X d)=0) ∧
      H.g q k N=1 ∧ H.g q (X (1,0)) N=0 ∧ H.g q (X (0,1)) N=0 ∧ H.g q N N=0 ∧ H.g q N (H.timeDirection q)>0

theorem ClassificationInput.other_end_actual_compact_marked_orbit_family_owns_the_true_second_exponential_transverse_with_original_pairings_on_its_own_uniform_disk
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P] [CompactSpace P]
    (γ:P→ℝ→M) (hγ:∀ y:P,Continuous (γ y)) (hb:Continuous (fun y:P => γ y 0))
    (L W:(q:M)→TVec q) (E:P→Fin 2→ℝ→SpaceTimeModel)
    (hO:∀ y:P,∀ t:ℝ,γ y t∈H.HplusClosed ∧ γ y t∈chronoFuture H.g H.timeDirection H.saturatedEnd)
    (hW:∀ p:M,∀ t∈(extChartAt STModel p).target,ContDiffAt ℝ ∞ (writtenTime W p) t)
    (hSc:∀ y:P,let q:=γ y 0;LightScreen (H.g q) (L q) (E y 0 0) (E y 1 0  ))
    (hNull:∀ y:P,let q:=γ y 0;H.g q (L q) (L q)=0)
    (hF:∀ y:P,let q:=γ y 0;H.g q (L q) (H.timeDirection q)<0)
    (hPair:∀ y:P,let q:=γ y 0;H.g q (L q) (W q)≠0)
    (hState:∀ y:P,ContinuousAt (fun x:P => writtenOriginalMarkedFrame (γ x) L (E x) (γ y 0) 0) y)
    (hDyn:∀ y:P,∀ p:M,γ y 0∈(extChartAt STModel p).source →
      let Z:=writtenOriginalMarkedFrame (γ y) L (E y) p
      let G:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) p)
      HasDerivAt Z (G (Z 0)) 0) :
    H.OwnsTrueOriginalZeroDiskTransverse γ L W E := by
  let b:=fun y:P => γ y 0
  let k:=fun y:P => L (b y)
  let U:=fun y:P => E y 0 0
  let V:=fun y:P => E y 1 0
  let lam:=fun q:M => -(H.g q (W q))
  have hInput(y:P)(p:M)(hp:b y∈(extChartAt STModel p).source) :=
    H.other_end_actual_original_marked_frame_ode_pays_the_screen_jacobi_initial_clock_and_radical_data (γ y) L (E y) lam p 0 (hDyn y p hp)
  obtain ⟨δ,hδ,hh⟩:=H.other_end_actual_all_noncentral_first_screen_points_have_the_unique_genuine_past_null_transverse
    b hb k U V (fun y => hO y 0) (fun y => ⟨hNull y,(hF y).ne,(hSc y).kX,(hSc y).kY⟩)
    (fun y => ⟨(hState y).snd.fst,(hState y).snd.snd⟩) γ
    (fun y => ⟨rfl,(hγ y).continuousAt,Eventually.of_forall (fun t => (hO y t).1),fun p hp => (hInput y p hp).1⟩)
    hF (fun y => (hState y).fst.snd) (fun y => ⟨(hSc y).XX,(hSc y).YY,(hSc y).XY⟩)
  obtain ⟨η,hη,hW'⟩:=H.other_end_actual_the_same_smooth_observer_keeps_nonzero_pairing_with_the_physical_parallel_radial_column_across_one_compact_native_disk
    γ L W E hb hW hPair hState
  refine ⟨min δ η,lt_min hδ hη,?_⟩
  intro a ha y
  let q:=H.originalMarkedOrbitDisk (γ y) (E y) a 0
  let K:=H.originalMarkedOrbitRadial (γ y) L (E y) (a,0)
  let N:=H.originalMarkedOrbitTransverse (γ y) L W (E y) (a,0)
  let X:=mfderiv 𝓘(ℝ,ℝ×ℝ) STModel (fun t:ℝ×ℝ => H.originalMarkedOrbitDisk (γ y) (E y) t 0) a
  let D:=H.originalHorizonPhysicalTransverse q K (X (1,0)) (X (0,1)) (H.timeDirection q)
  have h:=hh a (ha.trans_le (min_le_left _ _)) y
  obtain ⟨hK,hF',hX,hkN,hxN,hyN,hNN,hFN,_,hUnique⟩:=h
  have hN:N=D:=hUnique (W q) (hW' a (ha.trans_le (min_le_right _ _)) y)
  change H.g q K K=0 ∧ H.g q K (H.timeDirection q)<0 ∧ (∀ v:ℝ×ℝ,H.g q K (X v)=0) ∧
      H.g q K N=1 ∧ H.g q (X (1,0)) N=0 ∧ H.g q (X (0,1)) N=0 ∧ H.g q N N=0 ∧ H.g q N (H.timeDirection q)>0
  rw [hN]
  exact ⟨hK,hF',hX,hkN,hxN,hyN,hNN,hFN⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_compact_marked_orbit_family_owns_the_true_second_exponential_transverse_with_original_pairings_on_its_own_uniform_disk
