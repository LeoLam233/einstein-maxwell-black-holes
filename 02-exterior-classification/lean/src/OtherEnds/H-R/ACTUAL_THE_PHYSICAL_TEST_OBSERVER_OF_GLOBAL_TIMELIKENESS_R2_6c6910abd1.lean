import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_TWO_STAGE_EXPONENTIAL_TUBE_IS_SMOOTH_IN_THE_TRUE_ORIGINAL_GENERATOR_TIME_BOTH_SCREEN_COORDINATES_AND_TRANSVERSE_HEIGHT_ON_EACH_PHYSICAL_FRAME_ORBIT_R4
import TOD6_OTHER_END_ACTUAL_THE_TRUE_TIME_COLUMN_OF_THE_ORIGINAL_COMPACT_FRAMED_HORIZON_DISK_HAS_ONE_POSITIVE_COEFFICIENT_BETWEEN_ONE_HALF_AND_TWO_PAID_BY_THE_MARKED_ODE_R8
import TOD6_HORIZON_GENERATOR_ACTUAL_COMPACT_FRAME_FINITE_CHART_OFFSET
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


/-- No price, initial clock or time-column continuity is postulated.
All are recovered on one true disk from the physical initial states and
their own complete observer-normalized, marked equations. -/
theorem ClassificationInput.other_end_actual_the_same_smooth_observer_keeps_nonzero_pairing_with_the_physical_parallel_radial_column_across_one_compact_native_disk
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P] [CompactSpace P]
    (γ:P→ℝ→M) (L W:(q:M)→TVec q) (E:P→Fin 2→ℝ→SpaceTimeModel)
    (hb:Continuous (fun y:P => γ y 0)) (hW:∀ p:M,∀ t∈(extChartAt STModel p).target,ContDiffAt ℝ ∞ (writtenTime W p) t)
    (hPair:∀ x:P,let q:=γ x 0;H.g q (L q) (W q)≠0)
    (hState:∀ x:P,ContinuousAt (fun y:P => writtenOriginalMarkedFrame (γ y) L (E y) (γ x 0) 0) x) :
    ∃ δ>0,∀ a:ℝ×ℝ,‖a‖<δ → ∀ z:P,
      let q:=H.originalMarkedOrbitDisk (γ z) (E z) a 0
      H.g q (H.originalMarkedOrbitRadial (γ z) L (E z) (a,0)) (W q)≠0 := by
  let b:=fun x:P => γ x 0
  let k:=fun x:P => L (b x)
  let A:=fun q:(ℝ×ℝ)×P => H.originalMarkedOrbitDisk (γ q.2) (E q.2) q.1 0
  let K:=fun q:(ℝ×ℝ)×P => H.originalMarkedOrbitRadial (γ q.2) L (E q.2) (q.1,0)
  let T:=fun q:(ℝ×ℝ)×P => W (A q)
  let d:=fun q:(ℝ×ℝ)×P => H.g (A q) (K q) (T q)
  let R:=interior {q:(ℝ×ℝ)×P | d q≠0}
  have hRoom(x:P):((0:ℝ×ℝ),x)∈R:=by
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
      have hs:ContinuousAt (writtenTime W p) (e (A z)) :=
        (hW p _ (e.map_source hS)).continuousAt
      apply (hs.comp (f:=fun q:(ℝ×ℝ)×P => e (A q)) hR.fst).congr_of_eventuallyEq
      exact hFlight.mono (fun q hq => (horizon_frame_written_generator_physical_read W p (A q) hq.2.2).symm)
    have hPairC:ContinuousAt d z:=H.other_end_actual_pairing_of_two_moving_native_vectors_is_continuous_in_one_actual_chart A K T z p hS hF hR.snd hT
    have hBase:A z=b x:=by
      change H.actualExpBase (b x,(0:ℝ) • E x 0 0+(0:ℝ) • E x 1 0)=b x
      rw [zero_smul,zero_smul,zero_add]
      have h:=congrArg (fun v:M×SpaceTimeModel => v.1) (H.actualExpPhase_zero_launch (b x))
      exact h
    have hRad:K z=k x:=by
      change (H.generatorActualTransportEnd ((b x,(0:ℝ) • E x 0 0+(0:ℝ) • E x 1 0),k x)).2=k x
      rw [zero_smul,zero_smul,zero_add,H.other_end_actual_original_zero_displacement_radial_transport_fixes_the_entire_true_frame]
    have hD:d z≠0:=by
      change H.g (A z) (K z) (W (A z))≠0
      rw [hBase,hRad]
      exact hPair x
    exact mem_interior_iff_mem_nhds.mpr (hPairC.eventually_ne hD)
  obtain ⟨δ,hδ,hAll⟩:=horizon_generator_compact_frame_common_open_radius R isOpen_interior hRoom
  refine ⟨δ,hδ,?_⟩
  intro a ha z
  have hSub:R⊆{q:(ℝ×ℝ)×P | d q≠0}:=interior_subset
  exact hSub (hAll a ha z)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_the_same_smooth_observer_keeps_nonzero_pairing_with_the_physical_parallel_radial_column_across_one_compact_native_disk
