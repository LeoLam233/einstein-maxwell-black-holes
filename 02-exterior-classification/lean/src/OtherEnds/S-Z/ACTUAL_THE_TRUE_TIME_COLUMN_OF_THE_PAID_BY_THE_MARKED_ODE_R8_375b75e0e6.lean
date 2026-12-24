import TOD6_OTHER_END_ACTUAL_THE_SAME_AUTONOMOUS_PHYSICAL_MARKED_FRAME_EQUATION_PAYS_THE_EXACT_RADICAL_INITIAL_VELOCITY_AND_BOTH_COVARIANT_SCREEN_DERIVATIVES_FOR_THE_FIRST_DISK
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_SMOOTH_MARKED_GENERATOR_EQUATION_PAYS_ALL_TIME_JETS_REQUIRED_FOR_CONTINUITY_OF_THE_LONGITUDINAL_SCREEN_COLUMN_ON_ITS_COMPACT_ROUGH_FRAME_FIBER_R4
import TOD6_OTHER_END_ACTUAL_GENUINE_PARALLEL_TRANSPORT_AND_FIRST_SCREEN_BASE_HAVE_A_JOINT_CONTINUOUS_PHYSICAL_CHART_GERM_OVER_EVERY_ROUGH_COMPACT_INCOMING_FRAME_FAMILY_R4
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_NATIVE_ZERO_AREA_HORIZON_AND_FRAME_CLOCK_PRODUCE_A_COMMON_DISK_OF_GENUINE_PHYSICAL_LONGITUDINAL_DERIVATIVES_PARALLEL_TO_THE_OWN_RADIAL_GENERATOR_R7
import TOD6_OTHER_END_ACTUAL_COMPACT_ORIGINAL_RADIAL_SCREEN_CLOCKS_HAVE_A_SINGLE_STRICT_POSITIVE_PHYSICAL_COEFFICIENT_READ_FROM_THE_SAME_TIMELIKE_OBSERVER_R3
import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_ZERO_DISPLACEMENT_RADIAL_TRANSPORT_FIXES_THE_GENERATOR_AND_THE_COMPLETE_ORIGINAL_PHYSICAL_PHASE
import TOD6_OTHER_END_ACTUAL_AN_EXACT_WRITTEN_FIRST_DERIVATIVE_AND_THE_ACTUAL_TARGET_GERM_DETERMINE_THE_PHYSICAL_MANIFOLD_DERIVATIVE_WITHOUT_AN_EXTRA_SMOOTHNESS_PREMISE_R2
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
theorem ClassificationInput.other_end_actual_original_compact_marked_ordinary_horizon_supplies_a_single_native_disk_with_true_clock_bounded_away_from_zero
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P] [CompactSpace P]
    (γ:P→ℝ→M) (L:(q:M)→TVec q) (E:P→Fin 2→ℝ→SpaceTimeModel)
    (lam:(q:M)→TVec q→L[ℝ]ℝ)
    (hb:Continuous (fun y:P => γ y 0)) (hc:∀ y:P,ContinuousAt (γ y) 0)
    (hH:∀ y:P,γ y 0∈H.HplusClosed ∧ γ y 0∈chronoFuture H.g H.timeDirection H.saturatedEnd)
    (hSheet:∀ y:P,∀ᶠ s:ℝ in 𝓝 0,γ y s∈H.HplusClosed)
    (hSlots:∀ y:P,let b:=γ y 0
      H.g b (L b) (L b)=0 ∧ H.g b (L b) (H.timeDirection b)<0 ∧
      H.g b (L b) (E y 0 0)=0 ∧ H.g b (L b) (E y 1 0)=0)
    (hState:∀ y:P,ContinuousAt (fun x:P => writtenOriginalMarkedFrame (γ x) L (E x) (γ y 0) 0) y)
    (hDyn:∀ x:P,∀ p:M,γ x 0∈(extChartAt STModel p).source →
      let Z:=writtenOriginalMarkedFrame (γ x) L (E x) p
      let G:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector lam p)
      HasDerivAt Z (G (Z 0)) 0 ∧ ContDiffAt ℝ ∞ G (Z 0)) :
    let F:=fun (a:ℝ×ℝ) (x:P) (s:ℝ) => H.actualExpBase (γ x s,a.1 • E x 0 s+a.2 • E x 1 s)
    let K:=fun q:(ℝ×ℝ)×P => (H.generatorActualTransportEnd ((γ q.2 0,q.1.1 • E q.2 0 0+q.1.2 • E q.2 1 0),L (γ q.2 0))).2
    let A:=fun q:(ℝ×ℝ)×P => F q.1 q.2 0
    let J:=fun q:(ℝ×ℝ)×P => mfderiv RModel STModel (F q.1 q.2) 0 (1:ℝ)
    let d:=fun q:(ℝ×ℝ)×P => H.g (A q) (H.timeDirection (A q)) (K q)
    let α:=fun q:(ℝ×ℝ)×P => H.g (A q) (H.timeDirection (A q)) (J q)/d q
    ∃ ε>0,∀ a:ℝ×ℝ,‖a‖<ε → ∀ x:P,d (a,x)≠0 ∧ 1/2<α (a,x) ∧ α (a,x)<2 ∧ J (a,x)=α (a,x) • K (a,x) := by
  let b:=fun x:P => γ x 0
  let k:=fun x:P => L (b x)
  let F:=fun (a:ℝ×ℝ) (x:P) (s:ℝ) => H.actualExpBase (γ x s,a.1 • E x 0 s+a.2 • E x 1 s)
  let A:=fun q:(ℝ×ℝ)×P => F q.1 q.2 0
  let J:=fun q:(ℝ×ℝ)×P => mfderiv RModel STModel (F q.1 q.2) 0 (1:ℝ)
  let K:=fun q:(ℝ×ℝ)×P => (H.generatorActualTransportEnd ((b q.2,q.1.1 • E q.2 0 0+q.1.2 • E q.2 1 0),k q.2)).2
  let T:=fun q:(ℝ×ℝ)×P => H.timeDirection (A q)
  have hInput (x:P) (p:M) (hp:b x∈(extChartAt STModel p).source) :=
    H.other_end_actual_original_marked_frame_ode_pays_the_screen_jacobi_initial_clock_and_radical_data
      (γ x) L (E x) lam p 0 (hDyn x p hp).1
  obtain ⟨r,hr,hRad⟩:=H.other_end_actual_original_horizon_supplies_the_compact_disk_of_true_time_derivatives_of_its_genuine_frame_screens
    b hb k (fun x => E x 0 0) (fun x => E x 1 0) hH (fun x => ⟨(hSlots x).1,(hSlots x).2.1.ne,(hSlots x).2.2⟩)
    (fun x => ⟨(hState x).snd.fst,(hState x).snd.snd⟩) γ (fun x => ⟨rfl,hc x,hSheet x,fun p hp => (hInput x p hp).1⟩)
    (fun x s => E x 0 s) (fun x s => E x 1 s) (fun _ => ⟨rfl,rfl⟩) (fun x p hp => (hInput x p hp).2)
  have hCut (x:P):∀ᶠ q:(ℝ×ℝ)×P in 𝓝 (0,x),∃ a:ℝ,J q=a • K q := by
    have hh:∀ᶠ q:(ℝ×ℝ)×P in 𝓝 ((0:ℝ×ℝ),x),‖q.1‖<r :=
      (continuous_norm.comp continuous_fst).continuousAt.eventually (Iio_mem_nhds (by change ‖(0:ℝ×ℝ)‖<r; simpa only [norm_zero] using hr))
    exact hh.mono (fun q hq => (hRad q.1 hq q.2).2)
  have hRest (x:P) (s:ℝ):F 0 x s=γ x s:= by
    change H.actualExpBase (γ x s,(0:ℝ) • E x 0 s+(0:ℝ) • E x 1 s)=γ x s
    rw [zero_smul,zero_smul,zero_add]
    exact congrArg Prod.fst (H.actualExpPhase_zero_launch (γ x s))
  have hK₀ (x:P):K (0,x)=k x:=by
    change (H.generatorActualTransportEnd ((b x,(0:ℝ) • E x 0 0+(0:ℝ) • E x 1 0),k x)).2=k x
    rw [zero_smul,zero_smul,zero_add,H.other_end_actual_original_zero_displacement_radial_transport_fixes_the_entire_true_frame]
  have hCenter (x:P):J (0,x)=K (0,x) ∧ H.g (A (0,x)) (T (0,x)) (K (0,x))≠0 := by
    rw [hK₀]
    have hp : b x∈(extChartAt STModel (b x)).source:=mem_extChartAt_source _
    obtain ⟨_,hJ⟩:=other_end_actual_true_chart_target_germ_and_written_first_derivative_determine_the_physical_mfderivative
      (γ x) (0:ℝ) (b x) _ ((hc x).preimage_mem_nhds ((isOpen_extChartAt_source (b x)).mem_nhds hp)) (hInput x (b x) hp).1.hasFDerivAt
    have hDer : chartForward (b x) (b x) (mfderiv RModel STModel (γ x) 0 (1:ℝ))=chartForward (b x) (b x) (k x) := by
      simpa only [ContinuousLinearMap.toSpanSingleton_apply,one_smul] using hJ (1:ℝ)
    have he:mfderiv RModel STModel (γ x) 0 (1:ℝ)=k x :=
      ((chartBackward_forward (b x) (b x) hp _).symm.trans ((congrArg (chartBackward (b x) (b x)) hDer).trans (chartBackward_forward (b x) (b x) hp _)))
    refine ⟨?_,?_⟩
    · change mfderiv RModel STModel (F 0 x) 0 (1:ℝ)=k x
      rw [show F 0 x=γ x from funext (hRest x)]
      exact he
    · change H.g (F 0 x 0) (H.timeDirection (F 0 x 0)) (k x)≠0
      rw [hRest x 0]
      exact ((actualMetric_symmetry H.g H.lorentz (b x)) (H.timeDirection (b x)) (k x)).trans_ne (hSlots x).2.1.ne
  refine H.other_end_actual_original_radial_screen_clock_coefficient_is_measured_by_the_same_physical_observer_on_one_common_disk A K J T ?_ hCenter hCut
  intro x
  let z:(ℝ×ℝ)×P:=(0,x)
  let p:=b x
  let e:=extChartAt STModel p
  let B:=fun q:(ℝ×ℝ)×P => b q.2
  let u:=fun q:(ℝ×ℝ)×P => q.1.1 • E q.2 0 0+q.1.2 • E q.2 1 0
  have hp:b x∈e.source:=mem_extChartAt_source _
  have hb':ContinuousAt B z := hb.continuousAt.comp (f:=Prod.snd) continuous_snd.continuousAt
  have h₁:ContinuousAt (fun q:(ℝ×ℝ)×P => q.1.1) z:=continuous_fst.fst.continuousAt
  have h₂:ContinuousAt (fun q:(ℝ×ℝ)×P => q.1.2) z:=continuous_fst.snd.continuousAt
  have hh:ContinuousAt (fun q:(ℝ×ℝ)×P => q.1.1 • chartForward p (b q.2) (E q.2 0 0)+q.1.2 • chartForward p (b q.2) (E q.2 1 0)) z :=
    (h₁.smul ((hState x).snd.fst.comp (f:=Prod.snd) continuous_snd.continuousAt)).add (h₂.smul ((hState x).snd.snd.comp (f:=Prod.snd) continuous_snd.continuousAt))
  have hu:ContinuousAt (fun q:(ℝ×ℝ)×P => chartForward p (B q) (u q)) z :=by
    apply hh.congr_of_eventuallyEq
    filter_upwards [] with q
    exact ((chartForward p (B q)).map_add _ _).trans (congrArg₂ (·+·) ((chartForward p (B q)).map_smul _ _) ((chartForward p (B q)).map_smul _ _))
  obtain ⟨hFlight,hF,hR⟩:=H.other_end_actual_the_true_parallel_vector_and_first_exp_base_have_one_continuous_joint_germ_for_an_arbitrary_topological_frame_index
    B u (fun q => k q.2) z p hp hb' (show u z=(0:SpaceTimeModel) from by change (0:ℝ) • E x 0 0+(0:ℝ) • E x 1 0=(0:SpaceTimeModel); rw [zero_smul,zero_smul,zero_add])
    (ContinuousAt.comp (g:=fun y:P => e (b y)) (f:=Prod.snd) (hState x).fst.fst (continuous_snd.continuousAt (x:=z))) hu (ContinuousAt.comp (g:=fun y:P => chartForward p (b y) (k y)) (f:=Prod.snd) (hState x).fst.snd (continuous_snd.continuousAt (x:=z)))
  have hS:A z∈e.source:=hFlight.self_of_nhds.2.2
  have hT:ContinuousAt (fun q:(ℝ×ℝ)×P => chartForward p (A q) (T q)) z:=by
    have hs:ContinuousAt (writtenTime H.timeDirection p) (e (A z)) :=
      (H.direction_continuous p).continuousAt ((isOpen_extChartAt_target p).mem_nhds (e.map_source hS))
    apply (hs.comp (f:=fun q:(ℝ×ℝ)×P => e (A q)) hR.fst).congr_of_eventuallyEq
    exact hFlight.mono (fun q hq => (horizon_frame_written_generator_physical_read H.timeDirection p (A q) hq.2.2).symm)
  change ContinuousAt A z ∧ ContinuousAt (fun q:(ℝ×ℝ)×P => chartForward (A z) (A q) (K q)) z ∧
    ContinuousAt (fun q:(ℝ×ℝ)×P => chartForward (A z) (A q) (J q)) z ∧ ContinuousAt (fun q:(ℝ×ℝ)×P => chartForward (A z) (A q) (T q)) z
  have hAz:A z=p:=hRest x 0
  rw [hAz]
  exact ⟨hF,hR.snd,H.other_end_actual_genuine_complete_marked_ode_pays_rough_clock_column_continuity γ L E lam x p hp hb.continuousAt hc (hState x) (fun y => hDyn y p),hT⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_original_compact_marked_ordinary_horizon_supplies_a_single_native_disk_with_true_clock_bounded_away_from_zero
