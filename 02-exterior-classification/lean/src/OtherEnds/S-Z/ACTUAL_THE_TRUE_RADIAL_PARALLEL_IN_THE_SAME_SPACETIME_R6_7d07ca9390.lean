import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_COVECTOR_WRITTEN_READ_R3
import TOD6_OTHER_END_ACTUAL_GENUINE_PARALLEL_TRANSPORT_AND_FIRST_SCREEN_BASE_HAVE_A_JOINT_CONTINUOUS_PHYSICAL_CHART_GERM_OVER_EVERY_ROUGH_COMPACT_INCOMING_FRAME_FAMILY_R4
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_LINEAR_FIRST_SCREEN_EXPONENTIAL_REMAINS_UNIFORMLY_SPACELIKE_WITH_ITS_TRUE_TWO_SPATIAL_DERIVATIVES_ON_ONE_DISK_OVER_THE_ENTIRE_COMPACT_INCOMING_FAMILY_R5
import TOD6_OTHER_END_ACTUAL_EVERY_TRUE_ORIGINAL_RADIAL_PARALLEL_TRANSPORT_FLIGHT_PRESERVES_THE_ENTIRE_PHYSICAL_TWO_VECTOR_GRAM_MATRIX_R4
import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_ZERO_DISPLACEMENT_RADIAL_TRANSPORT_FIXES_THE_GENERATOR_AND_THE_COMPLETE_ORIGINAL_PHYSICAL_PHASE
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Future orientation is a *physical output*, by continuity at the
actual rest frames and compactness. Exact nullity is transported by
the original Levi-Civita flight, not inferred from smallness. -/
theorem ClassificationInput.other_end_actual_a_single_disk_keeps_the_real_native_radial_parallel_generator_future_null_over_every_compact_marked_incoming_frame
    (H:ClassificationInput (M:=M) (S:=S)) {P Q:Type*} [TopologicalSpace P] [CompactSpace P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] (b:P→M) (D:P→Q→L[ℝ]SpaceTimeModel)
    (k:(x:P)→TVec (b x)) (hb:Continuous b)
    (hD:∀ x:P,ContinuousAt (fun y:P => (chartForward (b x) (b y)).comp (D y)) x)
    (hk:∀ x:P,ContinuousAt (fun y:P => chartForward (b x) (b y) (k y)) x)
    (hn:∀ x:P,H.g (b x) (k x) (k x)=0) (hF:∀ x:P,H.g (b x) (k x) (H.timeDirection (b x))<0) :
    let F:=fun q:Q×P => H.actualExpBase (b q.2,D q.2 q.1)
    let d:=fun q:Q×P => ((b q.2,D q.2 q.1),k q.2)
    let K:=fun q:Q×P => (H.generatorActualTransportEnd (d q)).2
    ∃ ε>0,∀ w:Q,‖w‖<ε → ∀ y:P,let q:Q×P:=(w,y)
      H.GeneratorTransportFlight (d q) (H.generatorActualTransportEnd (d q)) ∧ H.g (F q) (K q) (K q)=0 ∧
        H.g (F q) (K q) (H.timeDirection (F q))<0 := by
  let F:=fun q:Q×P => H.actualExpBase (b q.2,D q.2 q.1)
  let d:=fun q:Q×P => ((b q.2,D q.2 q.1),k q.2)
  let K:=fun q:Q×P => (H.generatorActualTransportEnd (d q)).2
  let T:Set (Q×P):={q | H.GeneratorTransportFlight (d q) (H.generatorActualTransportEnd (d q)) ∧
    H.g (F q) (K q) (K q)=0 ∧ H.g (F q) (K q) (H.timeDirection (F q))<0}
  have hi (x:P) : ((0:Q),x)∈interior T := by
    let z:Q×P:=(0,x)
    let p:=b x
    let e:=extChartAt STModel p
    let b':=fun q:Q×P => b q.2
    let u:=fun q:Q×P => D q.2 q.1
    have hp : b x∈e.source := mem_extChartAt_source p
    have hb' : ContinuousAt b' z := hb.continuousAt.comp (f:=Prod.snd) continuous_snd.continuousAt
    have hB : ContinuousAt (fun q:Q×P => e (b' q)) z :=
      ((continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds hp)).comp (f:=b') hb'
    have hU : ContinuousAt (fun q:Q×P => chartForward p (b' q) (u q)) z := by
      let B:=fun y:P => (chartForward p (b y)).comp (D y)
      have hB₀:ContinuousAt (fun q:Q×P => B q.2) z:=ContinuousAt.comp (g:=B) (f:=Prod.snd) (hD x) (continuous_snd.continuousAt (x:=z))
      exact hB₀.clm_apply (continuous_fst.continuousAt (x:=z))
    obtain ⟨hFlight,hFC,hRead⟩:=H.other_end_actual_the_true_parallel_vector_and_first_exp_base_have_one_continuous_joint_germ_for_an_arbitrary_topological_frame_index
      b' u (fun q:Q×P => k q.2) z p hp hb' (D x).map_zero hB hU (ContinuousAt.comp (g:=fun y:P => chartForward p (b y) (k y)) (f:=Prod.snd) (hk x) (continuous_snd.continuousAt (x:=z)))
    have hS : F z∈e.source:=hFlight.self_of_nhds.2.2
    have ha : ContinuousAt (fun q:Q×P => chartForward p (F q) (H.timeDirection (F q))) z := by
      have hc : ContinuousAt (writtenTime H.timeDirection p) (e (F z)) :=
        (H.direction_continuous p).continuousAt ((isOpen_extChartAt_target p).mem_nhds (e.map_source hS))
      apply (hc.comp (f:=fun q:Q×P => e (F q)) hRead.fst).congr_of_eventuallyEq
      exact hFlight.mono (fun q hq => (horizon_frame_written_generator_physical_read H.timeDirection p (F q) hq.2.2).symm)
    have hPair:=H.other_end_actual_pairing_of_two_moving_native_vectors_is_continuous_in_one_actual_chart
      F K (fun q:Q×P => H.timeDirection (F q)) z p hS hFC hRead.snd ha
    have hF₀ : F z=b x := (H.other_end_actual_linear_original_screen_exponential_at_zero_has_its_full_untwisted_physical_mfderivative (b x) (D x)).1
    have hK₀ : K z=k x := by
      change (H.generatorActualTransportEnd ((b x,D x 0),k x)).2=k x
      rw [(D x).map_zero,H.other_end_actual_original_zero_displacement_radial_transport_fixes_the_entire_true_frame]
    have hNeg : H.g (F z) (K z) (H.timeDirection (F z))<0 := by
      rw [hK₀,hF₀]
      exact hF x
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hFlight,hPair.eventually (Iio_mem_nhds hNeg)] with q hq hTime
    have hBase : (H.generatorActualTransportEnd (d q)).1.1=F q := congrArg Prod.fst hq.2.1
    have hGram:=(H.other_end_actual_native_radial_transport_flight_preserves_all_three_physical_Gram_slots hq.1).2.2
    refine ⟨hq.1,?_,hTime⟩
    exact (congrArg (fun m:M => H.g m (K q) (K q)) hBase).symm.trans (hGram.trans (hn q.2))
  obtain ⟨ε,hε,h⟩:=horizon_generator_compact_frame_common_open_radius (interior T) isOpen_interior hi
  have hInc:interior T⊆T:=interior_subset
  exact ⟨ε,hε,fun w hw y => hInc (h w hw y)⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_a_single_disk_keeps_the_real_native_radial_parallel_generator_future_null_over_every_compact_marked_incoming_frame
