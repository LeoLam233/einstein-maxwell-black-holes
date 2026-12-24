import TOD6_OTHER_END_ACTUAL_ON_ONE_AND_THE_SAME_ORIGINAL_ORDINARY_COMPACT_UNIT_FLOW_THE_COMPLETE_TRUE_TUBE_HAS_POSITIVE_CLOCK_CANONICAL_NULL_TRANSVERSE_AND_EXACT_UNIT_SCREEN_PAIRINGS_AT_EVERY_REAL_TIME_R4
import TOD6_OTHER_END_ACTUAL_ALONG_EACH_TRUE_COMPLETE_MARKED_GENERATOR_THE_RETURNED_POINT_AND_BOTH_TRANSPORTED_SCREEN_PHASES_VARY_CONTINUOUSLY_IN_THE_ORIGINAL_COMPACT_BUNDLE_TOPOLOGY_R2
import TOD6_OTHER_END_ACTUAL_THE_COMPACT_ORIGINAL_MARKED_ODE_AND_ITS_ACTUAL_RETURN_CURVES_PAY_ONE_POSITIVE_RADIUS_ON_WHICH_EVERY_DISPLACED_PARALLEL_NULL_HAS_ITS_OWN_BASE_NONAFFINITY_IN_ONE_OF_FINITE_TRUE_SPACETIME_CHARTS_R3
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

theorem ClassificationInput.other_end_actual_raw_ordinary_unit_set_owns_one_uniform_physical_disk_rate_for_the_same_frame_orbits_primitive_and_positive_clock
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
          H.OwnsOriginalPositiveClockThroughoutEveryRealTubeTime γ L E ∧ H.OwnsTrueOriginalTransverseAtAllMarkedTimes γ L W E ∧ (∀ z:C,Continuous (σ z)) ∧ H.OwnsUniformFiniteChartRadialRate γ L E lam := by
  classical
  let b:=fun x:A => x.val.raw.1
  let k:=fun x:A => x.val.raw.2
  obtain ⟨W,L,a,f,C₀,ha,hf,hC₀,hL,hW,hC,hFib,γ,E,σ,P,hB,hRet,hSt,hDyn,hAt,hClock,hN,_⟩:=H.other_end_actual_one_raw_original_compact_ordinary_flow_pays_its_positive_clock_and_genuine_canonical_null_transverse_at_every_real_time O D hO hT A hA hU flow hId hFlow hH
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
  let lam:=fun q:M => -(H.g q (W q))
  let _ : CompactSpace C:=isCompact_iff_compactSpace.mp hC
  have hB₀(z:C):γ z 0=B z:=(h0 z).1
  have hγ₀:Continuous (fun z:C => γ z 0):=hB.congr (fun z => (hB₀ z).symm)
  have hσ(z:C):Continuous (σ z):=by
    apply H.other_end_actual_the_returned_raw_phase_and_two_original_screen_marks_are_continuous_along_each_complete_own_orbit
      O D A hA hU L W a (fun x => ⟨(hL x).1,(hL x).2.1⟩) (σ z) (γ z) (E z) (hRet z).1
    · intro s
      obtain ⟨q,u,v,_⟩:=(hRet z).2.2 s
      exact ⟨q,u,v⟩
    · intro t
      exact (hDyn z t (γ z t) (mem_extChartAt_source _)).1.continuousAt
  have hHγ(z:C)(s:ℝ):γ z s∈H.HplusClosed ∧ γ z s∈chronoFuture H.g H.timeDirection H.saturatedEnd:=by
    rw [((hRet z).2.2 s).1]
    exact hH (m (σ z s))
  have hSlot(z:C)(s:ℝ):let q:=γ z s
      H.g q (L q) (L q)=0 ∧ H.g q (L q) (H.timeDirection q)<0 ∧ H.g q (L q) (E z 0 s)=0 ∧ H.g q (L q) (E z 1 s)=0:=by
    let y:=σ z s
    let x:=m y
    obtain ⟨hq,hx,hy,_⟩:=(hRet z).2.2 s
    have h:=H.other_end_actual_same_positive_original_null_scale_and_both_marked_fiber_vectors_pay_real_screen_and_observer_slots
      (B y) (k x) (L (B y)) (W (B y)) (a x) (hL x).1 (hL x).2.1 (hU x.property).2.2.1
      (H.original_aux_unit_null_physical_phase_future O D x.val (hU x.property)).2 (hL x).2.2.1 y.val.2 y.property
    dsimp only
    rw [hq,hx,hy]
    exact ⟨h.2.1,h.2.2.2,h.1.kX,h.1.kY⟩
  refine ⟨W,L,a,f,C₀,ha,hf,hC₀,hL,hW,hC,hFib,γ,E,σ,P,hB,hRet,hSt,hDyn,hAt,hClock,hN,hσ,?_⟩
  rcases isEmpty_or_nonempty C with hE | hNE
  · let _ : IsEmpty C:=hE
    exact ⟨∅,1,zero_lt_one,fun z => isEmptyElim z⟩
  · let _ : Nonempty C:=hNE
    exact H.other_end_actual_compact_true_marked_frame_family_pays_one_radius_for_the_true_disk_covariant_rate_in_finitely_many_genuine_charts
      γ (fun z => (hRet z).1) hγ₀ L E lam σ (fun z => ⟨hσ z,(hRet z).2.1⟩) hr (fun z => hHγ z 0) (fun z => ⟨(hSlot z 0).1,(hSlot z 0).2.1.ne,(hSlot z 0).2.2⟩)
      (fun z => by rw [hB₀ z];exact hSt z) (fun z j t ht => ⟨(hDyn z t j ht).1,(hDyn z t j ht).2.1⟩) hClock
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_raw_ordinary_unit_set_owns_one_uniform_physical_disk_rate_for_the_same_frame_orbits_primitive_and_positive_clock
