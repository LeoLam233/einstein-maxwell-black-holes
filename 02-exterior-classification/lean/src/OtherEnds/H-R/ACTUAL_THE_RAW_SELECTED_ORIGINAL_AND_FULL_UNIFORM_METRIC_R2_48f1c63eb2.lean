import TOD6_OTHER_END_ACTUAL_ON_THE_RAW_ORIGINAL_COMPACT_ORDINARY_UNIT_NULL_PHASE_EVERY_MARK_OF_ONE_AND_THE_SAME_GENUINE_TUBE_HAS_UNBOUNDED_FUTURE_AFFINE_TIME_WITH_ITS_OWN_METRIC_AND_CLOSED_BUFFERED_ATLAS_R4
import TOD6_OTHER_END_ACTUAL_THE_SAME_ACTUAL_MARKED_TUBE_BASED_OVER_THE_SELECTED_OLD_CUT_HAS_NO_POSITIVE_CENTRAL_RETURN_AND_MISSES_THE_WHOLE_UPPER_ANNULUS_ON_A_REAL_UNIFORM_SCREEN_DISK_R3
import TOD6_OTHER_END_ACTUAL_THE_SELECTED_REAL_OLD_CUT_HAS_NO_CENTRAL_RETURN_AND_NO_POSITIVE_UPPER_ANNULUS_CONTACT_AT_ANY_ORIGINAL_GENERATOR_TIME_ON_THE_UNCHANGED_SCREEN_AND_HEIGHT_RADII_R3
import TOD6_OTHER_END_ACTUAL_ONE_ARBITRARILY_SMALL_EUCLIDEAN_TERMINAL_TUBE_HAS_THE_TRUE_SELECTED_CUT_START_SIGNED_DOC_HALF_FORBIDDEN_CENTRE_AND_WHOLE_UPPER_ANNULUS_SIMULTANEOUSLY_FOR_EVERY_MARK
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_BOUNDED_NONAFFINITY_IS_SMOOTH_IN_THE_ORIGINAL_TIME_OF_EACH_REAL_MARKED_ORBIT_FROM_ITS_OWN_NORMALIZED_FRAME_EQUATION_AND_SAME_PHYSICAL_OBSERVER_DUAL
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

theorem ClassificationInput.other_end_actual_bare_selected_compact_phase_pays_one_genuine_marked_family_with_unbounded_affine_clock_smooth_orbit_nonaffinity_selected_boundary_and_entire_metric
    [T2Space M] (H:ClassificationInput (M:=M) (S:=S)) (O:(p:M)→TVec p) (D:Set M)
    (hO:∀ j:M,∀ z∈(extChartAt STModel j).target,ContDiffAt ℝ ∞ (writtenTime O j) z) (hT:∀ q∈D,H.g q (O q) (O q)<0)
    (A:Set (OriginalHorizonPhase M)) (hA:IsCompact A) (hPop:A.Nonempty) (hU:A⊆H.originalAuxUnitNullPhysicalPhase O D)
    (flow:A→ℝ→A) (hId:∀ x:A,flow x 0=x)
    (hFlow:∀ x:A,∀ s:ℝ,H.OriginalNormalizedNullAt O (fun t:ℝ => (flow x t).val.raw) s)
    (hH:∀ x:A,x.val.raw.1∈H.HplusClosed ∧ x.val.raw.1∈chronoFuture H.g H.timeDirection H.saturatedEnd)
    (x₀:H.cutInExterior) (hΛ:∀ x:A,x.val.raw.1∈OriginalExteriorSideGerm.point '' closure (H.otherEndActualSeparatedOriginalCut x₀.val)) :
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
          (∀ z:C,∀ T:ℝ,∃ s:ℝ,0≤s ∧ T<horizonGeneratorAffineClock (fun t:ℝ=>f (m (σ z t))) s) ∧
          (∀ z:C,ContDiff ℝ ∞ (fun t:ℝ=>f (m (σ z t)))) ∧ H.OwnsEuclideanSelectedInfiniteBoundary x₀ γ L W E := by
  classical
  let b:=fun x:A => x.val.raw.1
  let k:=fun x:A => x.val.raw.2
  obtain ⟨W,L,a,f,C₀,ha,hf,hC₀,hL,hW,hC,hFib,γ,E,σ,P,hB,hRet,hSt,hDyn,hAt,hClock,hN,hσ,hRate,hDOC,hBarrier,hAll,hBuf,hFlights,hZ,hX,hMetric,hBAtlas,hInfinite⟩:=H.other_end_actual_bare_original_compact_unit_null_flow_owns_one_single_physical_marked_family_with_unbounded_future_affine_clock_at_every_mark O D hO hT A hA hPop hU flow hId hFlow hH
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
  have hLamb(z:C):γ z 0∈OriginalExteriorSideGerm.point '' closure (H.otherEndActualSeparatedOriginalCut x₀.val):=by rw [(h0 z).1];exact hΛ (m z)
  have h0Ann:=H.other_end_actual_original_marked_two_exponential_tube_has_a_central_nonreturn_and_an_entire_positive_upper_annulus_free_of_the_actual_selected_section
    x₀ γ hb L W E hW (fun z=>(hSlot z).2.2.1) (fun z=>(hSlot z).1) hSt' hLamb hN hDOC
  have hAnn:=H.other_end_actual_the_selected_cut_central_and_whole_annular_nonreturn_follow_every_true_time_of_a_restarted_marked_family_without_moving_the_annulus_or_the_component
    x₀ γ (fun z=>(hRet z).1) L W E σ hr hDyn' h0Ann
  have hBoundary:=H.other_end_actual_all_topological_infinite_affine_tube_boundary_data_belong_to_the_same_original_selected_label_and_genuine_euclidean_terminal_tube
    x₀ γ L W E hAt hDOC hBAtlas hAnn hLamb
  have hSm(z:C):ContDiff ℝ ∞ (fun t:ℝ=>f (m (σ z t))):=
    H.other_end_actual_same_nonaffinity_is_smooth_in_real_original_time_on_each_marked_generator_without_differentiating_the_compact_mark_space
      (γ z) (hRet z).1 L W (E z) _ hW (hDyn z)
  exact ⟨W,L,a,f,C₀,ha,hf,hC₀,hL,hW,hC,hFib,γ,E,σ,P,hB,hRet,hSt,hDyn,hAt,hClock,hN,hσ,hRate,hDOC,hBarrier,hAll,hBuf,hFlights,hZ,hX,hMetric,hBAtlas,hInfinite,hSm,hBoundary⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_bare_selected_compact_phase_pays_one_genuine_marked_family_with_unbounded_affine_clock_smooth_orbit_nonaffinity_selected_boundary_and_entire_metric
