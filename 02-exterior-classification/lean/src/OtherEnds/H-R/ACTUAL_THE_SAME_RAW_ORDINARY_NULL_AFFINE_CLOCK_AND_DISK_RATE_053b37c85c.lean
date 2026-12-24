import TOD6_OTHER_END_ACTUAL_THE_RAW_ORDINARY_UNIT_NULL_FLOW_AND_ITS_OWN_BOUNDED_AFFINE_PRIMITIVE_JOINTLY_PAY_ONE_GENUINE_FINITE_CHART_RADIUS_FOR_THE_COVARIANT_TIME_RATE_ON_EVERY_ENTIRE_FIRST_RADIAL_FLIGHT_R5
import TOD6_OTHER_END_ACTUAL_THE_RAW_ORDINARY_COMPACT_UNIT_NULL_FLOW_HAS_A_COMMON_TRUE_DOC_POSITIVE_HEIGHT_HALF_TUBE_FOR_EVERY_REAL_TIME_OF_ITS_OWN_OBSERVER_NORMALIZED_GEODESIC_AND_CANONICAL_SCREEN_MARKS_R3
import TOD6_OTHER_END_ACTUAL_THE_REAL_COMPACT_ORDINARY_MARKED_FRAME_FAMILY_HAS_ONE_UNIFORM_TWO_STAGE_TUBE_INSIDE_ANY_TRUE_OPEN_SPACETIME_NEIGHBORHOOD_OF_ITS_AXIS_IN_PARTICULAR_ABOVE_HALF_THE_FIXED_TIMELIKE_LINE_GAP_R2
import TOD6_OTHER_END_ACTUAL_THE_GERMS_OF_TWO_TRUE_TUBES_THROUGH_AN_IDENTICAL_PHYSICAL_MARKED_STATE_AGREE_FOR_ALL_DISPLACEMENTS_IN_ONE_COMMON_TIME_NEIGHBORHOOD_WITHOUT_A_GLOBAL_CHOICE_OF_FRAME_FLOW_R2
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

def ClassificationInput.OwnsTrueAllTimeStationaryBarrier
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} (γ:P→ℝ→M) (L W:(p:M)→TVec p) (E:P→Fin 2→ℝ→SpaceTimeModel):Prop:=
  ∀ χ:ℝ,0<χ → ∃ δ>0,∀ w:ℝ×(ℝ×ℝ),‖w‖<δ → ∀ y:P,∀ s:ℝ,
    let q:=H.originalMarkedOrbitTube (γ y) L W (E y) (w.1,(w.2,s)); -(χ/2)<H.g q (H.T q) (H.T q)

theorem ClassificationInput.other_end_actual_raw_ordinary_null_flow_simultaneously_owns_a_true_DOC_half_and_the_real_fixed_timelike_barrier_in_the_same_tube_as_its_original_primitive_and_disk_rates
    [T2Space M] (H:ClassificationInput (M:=M) (S:=S)) (O:(p:M)→TVec p) (D:Set M)
    (hO:∀ j:M,∀ z∈(extChartAt STModel j).target,ContDiffAt ℝ ∞ (writtenTime O j) z) (hT:∀ q∈D,H.g q (O q) (O q)<0)
    (A:Set (OriginalHorizonPhase M)) (hA:IsCompact A) (hU:A⊆H.originalAuxUnitNullPhysicalPhase O D)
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
          H.OwnsOriginalPositiveClockThroughoutEveryRealTubeTime γ L E ∧ H.OwnsTrueOriginalTransverseAtAllMarkedTimes γ L W E ∧ (∀ z:C,Continuous (σ z)) ∧ H.OwnsUniformFiniteChartRadialRate γ L E lam ∧ H.OwnsOriginalDOCAtPositiveTubeHeightsAtEveryTime γ L W E ∧ H.OwnsTrueAllTimeStationaryBarrier γ L W E := by
  classical
  let b:=fun x:A => x.val.raw.1
  let k:=fun x:A => x.val.raw.2
  obtain ⟨W,L,a,f,C₀,ha,hf,hC₀,hL,hW,hC,hFib,γ,E,σ,P,hB,hRet,hSt,hDyn,hAt,hClock,hN,hσ,hRate⟩:=H.other_end_actual_raw_ordinary_unit_set_owns_one_uniform_physical_disk_rate_for_the_same_frame_orbits_primitive_and_positive_clock O D hO hT A hA hU flow hId hFlow hH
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
  have hΓ(z:C):γ z 0=B0 z ∧ ContinuousAt (γ z) 0 ∧ (∀ᶠ t in 𝓝 (0:ℝ),γ z t∈H.HplusClosed) ∧
    ∀ j:M,B0 z∈(extChartAt STModel j).source → HasDerivAt (fun t:ℝ => (extChartAt STModel j) (γ z t)) (chartForward j (B0 z) (K0 z)) 0:=by
    refine ⟨rfl,(hRet z).1.continuousAt,Eventually.of_forall (fun t => (hO' z t).1),?_⟩
    intro j hj
    let P₁:=ContinuousLinearMap.fst ℝ GeodesicState (SpaceTimeModel×SpaceTimeModel)
    let P₂:=ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel
    exact (P₂.comp P₁).hasFDerivAt.comp_hasDerivAt 0 (hDyn z 0 j hj).1
  obtain ⟨τ,hτ,hOA⟩:=H.other_end_actual_native_first_screen_disk_has_one_uniform_radius_on_the_real_original_visible_sheet
    B0 hb K0 X0 Y0 (fun z => hO' z 0) (fun z => ⟨(hSlot z).2.1,(hSlot z).2.2.2.ne,(hSlot z).1.kX,(hSlot z).1.kY⟩)
    (fun z => ⟨(hSt' z).snd.fst,(hSt' z).snd.snd⟩) γ hΓ
  have hRaw(a':ℝ×ℝ)(hα:‖a'‖<τ)(z:C)(s:ℝ):let q:=H.originalMarkedOrbitDisk (γ z) (E z) a' s
      q∈H.HplusClosed ∧ q∈chronoFuture H.g H.timeDirection H.saturatedEnd:=by
    let y:=σ z s
    let fn:=fun (p:M) (u v:SpaceTimeModel) => H.actualExpBase (p,genuineScreenDiskLaunch u v a')
    let pred:=fun q:M => q∈H.HplusClosed ∧ q∈chronoFuture H.g H.timeDirection H.saturatedEnd
    have hA:pred (fn (γ y 0) (E y 0 0) (E y 1 0)):=hOA a' hα y
    have hEq:fn (γ z s) (E z 0 s) (E z 1 s)=fn (γ y 0) (E y 0 0) (E y 1 0):=
      (congrArg (fun q:M => fn q (E z 0 s) (E z 1 s)) (hr z s).1).trans (congrArg₂ (fn (γ y 0)) ((hr z s).2 0) ((hr z s).2 1))
    exact (congrArg pred hEq).mpr hA
  obtain ⟨δ,hδ,η,hη,hSide⟩:=H.other_end_actual_the_original_positive_radical_clock_and_the_same_continuous_transverse_native_phase_pay_a_true_DOC_half_tube_on_one_full_compact_screen_disk
    γ hb L W E hW (fun z => (hSlot z).2.2.1) (fun z => (hSlot z).1) hSt' ⟨τ,hτ,hRaw⟩ hClock hN

  have same(z:C)(s r:ℝ)(d:ℝ×ℝ):H.originalMarkedOrbitTube (γ z) L W (E z) (r,(d,s))=H.originalMarkedOrbitTube (γ (σ z s)) L W (E (σ z s)) (r,(d,0)):=by
    let y:=σ z s
    let j:=γ z s
    have hJ:=H.other_end_actual_identical_original_marked_frames_give_one_physical_tube_germ_for_all_heights_and_all_screen_displacements j L W (γ z) (γ y) (hRet z).1 (hRet y).1 (E z) (E y) s 0 (hr z s).1 (hr z s).2 (mem_extChartAt_source _) (fun t ht => ⟨(hDyn z t j ht).1,(hDyn z t j ht).2.1⟩) (fun t ht => (hDyn y t j ht).1)
    simpa only [add_zero] using hJ.self_of_nhds r d
  refine ⟨W,L,a,f,C₀,ha,hf,hC₀,hL,hW,hC,hFib,γ,E,σ,P,hB,hRet,hSt,hDyn,hAt,hClock,hN,hσ,hRate,?_,?_⟩
  · refine ⟨δ,hδ,η,hη,?_⟩
    intro z s a' ha' r hr'
    rw [same z s r a']
    exact hSide (σ z s) a' ha' r hr'
  · intro χ hχ
    obtain ⟨d,hd,hB'⟩:=H.other_end_actual_same_true_marked_tube_stays_above_half_the_fixed_physical_timelike_line_gap_uniformly_in_all_three_transverse_parameters
      γ hb L W E hW (fun z => (hSlot z).2.2.1) (fun z => (hSlot z).1) hSt' (fun z => hO' z 0) χ hχ
    refine ⟨d,hd,?_⟩
    intro w hw z s
    dsimp only
    rw [same z s w.1 w.2]
    exact hB' w hw (σ z s)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_raw_ordinary_null_flow_simultaneously_owns_a_true_DOC_half_and_the_real_fixed_timelike_barrier_in_the_same_tube_as_its_original_primitive_and_disk_rates
