import TOD6_OTHER_END_ACTUAL_ONE_RAW_ORDINARY_COMPACT_PHASE_FAMILY_OWNS_THE_SAME_AFFINE_METRIC_CLOCK_CLOSED_CHART_BUFFERS_CANONICAL_FLIGHTS_RADIAL_NULL_GERMS_AND_TRUE_DOC_BARRIER
import TOD6_OTHER_END_ACTUAL_AT_ZERO_HEIGHT_ON_EVERY_DISPLACED_FIRST_DISK_THE_INTRINSIC_RADIAL_TIME_PAIRING_IS_THE_ORIGINAL_POSITIVE_CLOCK_AND_EVERY_RADIAL_SCREEN_PAIRING_VANISHES_IN_THE_SAME_TUBE_R3
import TOD6_OTHER_END_ACTUAL_THE_ENTIRE_NATIVE_TWO_VECTOR_SCREEN_IS_UNIFORMLY_SPACELIKE_AND_ITS_MIXED_TIME_PAIRING_IS_LINEAR_IN_HEIGHT_AND_SCREEN_NORM_AT_EVERY_REAL_ORIGINAL_MARKED_TIME_R2
import TOD6_OTHER_END_ACTUAL_THE_PAST_SIGN_OF_THE_GENUINE_NULL_RADIAL_HEIGHT_COLUMN_HOLDS_AT_ALL_POSITIVE_HEIGHTS_OF_ONE_SHARED_DISK_AT_EVERY_REAL_GENERATOR_TIME_IN_THE_ORIGINAL_TIME_ORIENTATION
import TOD6_OTHER_END_ACTUAL_THE_CLOSED_FINITE_CHART_BUFFERS_OF_THE_ORIGINAL_TUBE_AND_A_UNIFORM_TRUE_JACOBIAN_LOWER_PRICE_PERSIST_IN_ITS_ACTUAL_EUCLIDEAN_TERMINAL_SCREEN_AT_ALL_TIMES
import TOD6_OTHER_END_ACTUAL_ALL_TRUE_ORIGINAL_FINITE_AND_INFINITE_AFFINE_TUBE_METRIC_SLOTS_COEXIST_ON_ONE_COMMON_MARKED_RADIUS_WITH_THE_SAME_PHYSICAL_ALPHA_KAPPA_AND_THE_ORIGINAL_TIME_ORIENTATION_R2
import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_NATIVE_METRIC_AND_CLOSED_JACOBIAN_BUFFERS_PAY_EVERY_FINITE_PHYSICAL_TUBE_POINT_OF_THE_REAL_EUCLIDEAN_TERMINAL_TUBE_WITH_ITS_OWN_KAPPA_R4
import TOD6_OTHER_END_ACTUAL_THE_FINITE_AFFINE_CLOCK_BRANCH_OF_THE_REAL_ORDINARY_GENERATOR_IS_IMPOSSIBLE_FROM_ITS_OWN_GENUINE_METRIC_CHART_BUFFERS_TRUE_DOC_HALF_AND_FIXED_STATIONARY_LINE_R5
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5600
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable [MeasurableSpace M] [BorelSpace M]

theorem ClassificationInput.other_end_actual_bare_original_compact_unit_null_flow_owns_one_single_physical_marked_family_with_unbounded_future_affine_clock_at_every_mark
    [T2Space M] (H:ClassificationInput (M:=M) (S:=S)) (O:(p:M)→TVec p) (D:Set M)
    (hO:∀ j:M,∀ z∈(extChartAt STModel j).target,ContDiffAt ℝ ∞ (writtenTime O j) z) (hT:∀ q∈D,H.g q (O q) (O q)<0)
    (A:Set (OriginalHorizonPhase M)) (hA:IsCompact A) (hPop:A.Nonempty) (hU:A⊆H.originalAuxUnitNullPhysicalPhase O D)
    (flow:A→ℝ→A) (hId:∀ x:A,flow x 0=x)
    (hFlow:∀ x:A,∀ s:ℝ,H.OriginalNormalizedNullAt O (fun t:ℝ => (flow x t).val.raw) s)
    (hH:∀ x:A,x.val.raw.1∈H.HplusClosed ∧ x.val.raw.1∈chronoFuture H.g H.timeDirection H.saturatedEnd) :
    let b:=fun x:A => x.val.raw.1
    let k:=fun x:A => x.val.raw.2
    ∃ (W L:(q:M)→TVec q) (a f:A→ℝ) (C₀:ℝ),Continuous a ∧ Continuous f ∧ 0<C₀ ∧
      (∀ x:A,0<a x ∧ L (b x)=a x • k x ∧ FutureTimelike H.g H.timeDirection (b x) (W (b x)) ∧ |f x|≤C₀) ∧
      (∀ j:M,∀ z∈(extChartAt STModel j).target,ContDiffAt ℝ ∞ (writtenTime W j) z) ∧
      let F:=fun x:A => H.originalMarkedTwoScreenFiber (b x) (k x) (W (b x))
      let C: Set (A×(OriginalHorizonPhase M×OriginalHorizonPhase M)) := {u | u.2∈F u.1}
      IsCompact C ∧ (∀ x:A,∃ z:C,z.val.1=x) ∧
        let m:=fun z:C => z.val.1
        let B:=fun z:C => b (m z)
        let U:=fun z:C => z.val.2.1.raw.2
        let V:=fun z:C => z.val.2.2.raw.2
        let lam:=fun q:M => -(H.g q (W q))
        ∃ (γ:C→ℝ→M) (E:C→Fin 2→ℝ→SpaceTimeModel) (σ:C→ℝ→C) (P:C→ℝ→ℝ),
          Continuous B ∧
          (∀ z:C,Continuous (γ z) ∧ σ z 0=z ∧ ∀ s:ℝ,γ z s=B (σ z s) ∧ E z 0 s=U (σ z s) ∧ E z 1 s=V (σ z s) ∧
            HasDerivAt (P z) (f (m (σ z s))) s) ∧
          (∀ z:C,ContinuousAt (fun x:C => writtenOriginalMarkedFrame (γ x) L (E x) (B z) 0) z) ∧
          (∀ z:C,∀ s:ℝ,∀ j:M,γ z s∈(extChartAt STModel j).source →
            let X:=writtenOriginalMarkedFrame (γ z) L (E z) j
            let G:=originalMarkedFrameField (coordTensor H.g j) (horizonFrameWrittenCovector lam j)
            HasDerivAt X (G (X s)) s ∧ ContDiffAt ℝ ∞ G (X s) ∧
              H.realOrdinaryKappaRead lam j (γ z s) (L (γ z s))=f (m (σ z s))) ∧ H.OwnsActualAllTimeOriginalTubeAtlas γ L W E ∧
          H.OwnsOriginalPositiveClockThroughoutEveryRealTubeTime γ L E ∧ H.OwnsTrueOriginalTransverseAtAllMarkedTimes γ L W E ∧ (∀ z:C,Continuous (σ z)) ∧ H.OwnsUniformFiniteChartRadialRate γ L E lam ∧ H.OwnsOriginalDOCAtPositiveTubeHeightsAtEveryTime γ L W E ∧ H.OwnsTrueAllTimeStationaryBarrier γ L W E ∧
          H.OwnsOriginalAllTimeAffineMetricCancellation γ L W E σ (fun z:C=>f (m z)) ∧
          H.OwnsOriginalClosedFiniteTubeAtlas γ L W E ∧ H.OwnsActualSecondStageRadialFlights γ L W E ∧
          H.OwnsIntrinsicOpenRadialNullGerms γ L W E ∧ H.OwnsAllTimeRadialCrossConstancy γ L W E ∧
          H.OwnsEntireIntrinsicOrdinaryAffineTubeMetric γ L W E σ (fun z:C=>f (m z)) ∧ H.OwnsEuclideanClosedTerminalTubeAtlas γ L W E ∧
          ∀ z:C,∀ T:ℝ,∃ s:ℝ,0≤s ∧ T<horizonGeneratorAffineClock (fun t:ℝ=>f (m (σ z t))) s := by
  classical
  let b:=fun x:A => x.val.raw.1
  let k:=fun x:A => x.val.raw.2
  obtain ⟨W,L,a,f,C₀,ha,hf,hC₀,hL,hW,hC,hFib,γ,E,σ,P,hB,hRet,hSt,hDyn,hAt,hClock,hN,hσ,hRate,hDOC,hBarrier,hAll,hBuf,hFlights,hZ,hX⟩:=H.other_end_actual_one_original_compact_phase_family_owns_the_same_true_DOC_and_stationary_barrier_all_time_quadratic_metric_closed_buffers_and_radial_cross_constraints O D hO hT A hA hPop hU flow hId hFlow hH
  let F:=fun x:A => H.originalMarkedTwoScreenFiber (b x) (k x) (W (b x))
  let C:Set (A×(OriginalHorizonPhase M×OriginalHorizonPhase M)):={u | u.2∈F u.1}
  let m:=fun z:C => z.val.1
  let B:=fun z:C => b (m z)
  let U:=fun z:C => z.val.2.1.raw.2
  let V:=fun z:C => z.val.2.2.raw.2
  have h0(z:C):γ z 0=B z ∧ E z 0 0=U z ∧ E z 1 0=V z:=by
    obtain ⟨q,x,y,_⟩:=(hRet z).2.2 0
    have h := (hRet z).2.1
    exact ⟨q.trans (congrArg B h),x.trans (congrArg U h),y.trans (congrArg V h)⟩
  have hr(z:C)(s:ℝ):γ z s=γ (σ z s) 0 ∧ ∀ i:Fin 2,E z i s=E (σ z s) i 0:=by
    obtain ⟨q,x,y,_⟩:=(hRet z).2.2 s
    refine ⟨q.trans (h0 _).1.symm,?_⟩
    intro i
    fin_cases i
    · exact x.trans (h0 _).2.1.symm
    · exact y.trans (h0 _).2.2.symm
  have hSlot(z:C):LightScreen (H.g (γ z 0)) (L (γ z 0)) (E z 0 0) (E z 1 0) ∧
      H.g (γ z 0) (L (γ z 0)) (L (γ z 0))=0 ∧ H.g (γ z 0) (L (γ z 0)) (W (γ z 0))≠0 ∧
      H.g (γ z 0) (L (γ z 0)) (H.timeDirection (γ z 0))<0:=by
    let x:=m z
    rw [(h0 z).1,(h0 z).2.1,(h0 z).2.2]
    exact H.other_end_actual_same_positive_original_null_scale_and_both_marked_fiber_vectors_pay_real_screen_and_observer_slots
      (B z) (k x) (L (B z)) (W (B z)) (a x) (hL x).1 (hL x).2.1 (hU x.property).2.2.1
      (H.original_aux_unit_null_physical_phase_future O D x.val (hU x.property)).2 (hL x).2.2.1 z.val.2 z.property
  let _ : CompactSpace C:=isCompact_iff_compactSpace.mp hC
  have hO'(z:C)(s:ℝ):γ z s∈H.HplusClosed ∧ γ z s∈chronoFuture H.g H.timeDirection H.saturatedEnd:=by
    rw [((hRet z).2.2 s).1]
    exact hH (m (σ z s))
  have hb:Continuous (fun z:C => γ z 0):=hB.congr (fun z => (h0 z).1.symm)
  let B0:=fun z:C => γ z 0
  let K0:=fun z:C => L (B0 z)
  let X0:=fun z:C => E z 0 0
  let Y0:=fun z:C => E z 1 0
  have hSt'(x:C):ContinuousAt (fun y:C => writtenOriginalMarkedFrame (γ y) L (E y) (γ x 0) 0) x:=by rw [(h0 x).1];exact hSt x
  obtain ⟨a₀,ha₀⟩:=hPop
  obtain ⟨z₀,_⟩:=hFib ⟨a₀,ha₀⟩
  let _ : Nonempty C:=⟨z₀⟩
  have hDyn'(z:C)(j:M)(s:ℝ)(hj:γ z s∈(extChartAt STModel j).source):
      let Z:=writtenOriginalMarkedFrame (γ z) L (E z) j
      let G:=originalMarkedFrameField (coordTensor H.g j) (horizonFrameWrittenCovector (fun q:M=>-(H.g q (W q))) j)
      HasDerivAt Z (G (Z s)) s ∧ ContDiffAt ℝ ∞ G (Z s):=⟨(hDyn z s j hj).1,(hDyn z s j hj).2.1⟩
  have hRad:=H.other_end_actual_native_radial_timestamp_and_spatial_pairings_on_the_entire_zero_height_first_disk_are_its_physical_clock_and_zero γ L W E hAt hClock hN
  have hScreen:=H.other_end_actual_native_original_screen_metric_and_time_screen_cross_slot_have_uniform_full_vector_prices_at_every_real_orbit_time
    γ (fun z=>(hRet z).1) hb L W E σ hr hW (fun z=>(hSlot z).1) (fun z=>(hSlot z).2.2.1) hSt' hDyn' hAt hClock hN
  have hPast:=H.other_end_actual_true_radial_column_has_positive_original_time_pairing_at_every_real_orbit_time_on_one_common_positive_height_disk
    γ (fun z=>(hRet z).1) L W E σ hr hDyn' hAt hFlights hN
  have hMetric:=H.other_end_actual_same_tube_owns_every_intrinsic_C30R_terminal_metric_slot_on_one_true_uniform_screen_and_positive_height_at_every_original_time
    γ L W E σ (fun z:C=>f (m z)) hZ hX hRad hPast hAll hScreen
  have hBAtlas:=H.other_end_actual_same_closed_physical_buffers_and_a_uniform_lower_jacobian_margin_transfer_to_all_real_euclidean_terminal_times_and_screen_directions γ L W E hBuf
  have hFinite:=H.other_end_actual_every_positive_euclidean_terminal_point_of_the_original_marked_tube_owns_the_real_finite_affine_C30R_geometry_without_any_additional_pointwise_data
    γ L W E σ (fun z:C=>f (m z)) hAt hBAtlas hMetric
  have hm:Continuous m:=continuous_fst.comp continuous_subtype_val
  obtain ⟨x,hx⟩:=NormedSpace.exists_lt_norm ℝ SpaceModel H.R
  have hInfinite(z:C)(T:ℝ):∃ s:ℝ,0≤s ∧ T<horizonGeneratorAffineClock (fun t:ℝ=>f (m (σ z t))) s:=by
    by_contra! h
    have hK(s:ℝ)(_hs:0≤s):f (m (σ z s))≤C₀:=(le_abs_self _).trans (hL _).2.2.2
    exact H.other_end_actual_finite_affine_branch_of_a_true_compact_marked_ordinary_tube_is_impossible_from_its_own_closed_atlas_real_DOC_split_stationary_barrier_and_original_intrinsic_metric
      γ L W E σ (fun z:C=>f (m z)) hBAtlas hFinite hDOC hBarrier z x hx C₀ (max 1 T) hC₀.le
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (hf.comp (hm.comp (hσ z))) hK (fun s hs=>(h s hs).trans (le_max_right _ _))
  exact ⟨W,L,a,f,C₀,ha,hf,hC₀,hL,hW,hC,hFib,γ,E,σ,P,hB,hRet,hSt,hDyn,hAt,hClock,hN,hσ,hRate,hDOC,hBarrier,hAll,hBuf,hFlights,hZ,hX,hMetric,hBAtlas,hInfinite⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_bare_original_compact_unit_null_flow_owns_one_single_physical_marked_family_with_unbounded_future_affine_clock_at_every_mark
