import TOD6_OTHER_END_ACTUAL_THE_RAW_ORDINARY_UNIT_FLOW_PRODUCES_ITS_ACTUAL_POSITIVE_DISK_CLOCK_AND_DIFFERENTIABLE_FIRST_DISK_TIME_CURVES_ON_ONE_SLAB_FOR_ALL_REAL_TIMES_OF_ALL_ITS_GENUINE_MARKED_ORBITS_R3
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_CANONICAL_NULL_NORMAL_AND_BOTH_SPATIAL_DISK_JETS_RESTART_LITERALLY_AT_THE_SAME_PHYSICAL_FRAME_AND_THE_UNIT_PAIR_HOLDS_THROUGHOUT_EVERY_RETURNED_ORBIT_TIME_R3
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

theorem ClassificationInput.other_end_actual_one_raw_original_compact_ordinary_flow_pays_its_positive_clock_and_genuine_canonical_null_transverse_at_every_real_time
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
          H.OwnsOriginalPositiveClockThroughoutEveryRealTubeTime γ L E ∧ H.OwnsTrueOriginalTransverseAtAllMarkedTimes γ L W E ∧ ∀ z:C,H.OwnsRealRadialScreenDiskRate (γ z) L (E z) (f (m z)) := by
  classical
  let b:=fun x:A => x.val.raw.1
  let k:=fun x:A => x.val.raw.2
  obtain ⟨W,L,a,f,C₀,ha,hf,hC₀,hL,hW,hC,hFib,γ,E,σ,P,hB,hRet,hSt,hDyn,hAt,hClock,hRate⟩:=H.other_end_actual_raw_original_unit_null_flow_supplies_the_same_genuine_positive_first_disk_clock_on_a_single_radius_at_every_real_original_marked_time O D hO hT A hA hU flow hId hFlow hH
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
  have hN:=H.other_end_actual_compact_marked_orbit_family_owns_the_true_second_exponential_transverse_with_original_pairings_on_its_own_uniform_disk
    γ (fun z => (hRet z).1) hb L W E hO' hW (fun z => (hSlot z).1) (fun z => (hSlot z).2.1)
    (fun z => (hSlot z).2.2.2) (fun z => (hSlot z).2.2.1) (fun z => by rw [(h0 z).1];exact hSt z)
    (fun z j hj => (hDyn z 0 j hj).1)
  refine ⟨W,L,a,f,C₀,ha,hf,hC₀,hL,hW,hC,hFib,γ,E,σ,P,hB,hRet,hSt,hDyn,hAt,hClock,?_,hRate⟩
  exact H.other_end_actual_the_true_transverse_and_spatial_jets_at_all_times_are_paid_by_the_same_uniform_physical_reset_disk γ L W E σ hr hN
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_one_raw_original_compact_ordinary_flow_pays_its_positive_clock_and_genuine_canonical_null_transverse_at_every_real_time
