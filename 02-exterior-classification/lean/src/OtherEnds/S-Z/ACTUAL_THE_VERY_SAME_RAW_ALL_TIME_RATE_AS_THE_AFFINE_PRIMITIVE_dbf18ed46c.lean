import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_ORDINARY_UNIT_FLOW_ITSELF_PAYS_ONE_FINITE_TUBE_ATLAS_AT_EVERY_REAL_TIME_WITH_THE_SAME_TRUE_OBSERVER_SCREEN_FRAMES_BOUNDED_CLOCK_AND_ACTUAL_FOUR_COLUMN_JACOBIAN_PRICES_R2
import TOD6_OTHER_END_ACTUAL_THE_RAW_COMPACT_ORDINARY_PHASE_FLOW_PAYS_THE_SAME_UNIFORMLY_BOUNDED_NONAFFINITY_FOR_EVERY_GENUINE_INCOMING_FRAME_AND_ITS_WHOLE_PHYSICAL_RADIAL_DISK
import TOD6_OTHER_END_ACTUAL_THE_TRUE_TIME_COLUMN_OF_THE_ORIGINAL_COMPACT_FRAMED_HORIZON_DISK_HAS_ONE_POSITIVE_COEFFICIENT_BETWEEN_ONE_HALF_AND_TWO_PAID_BY_THE_MARKED_ODE_R8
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

def ClassificationInput.OwnsRealPositiveClockOnTheseMarkedOrbits
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} (γ:P→ℝ→M)
    (L:(q:M)→TVec q) (E:P→Fin 2→ℝ→SpaceTimeModel) : Prop :=
    let F:=fun (a:ℝ×ℝ) (x:P) (s:ℝ) => H.actualExpBase (γ x s,a.1 • E x 0 s+a.2 • E x 1 s)
    let K:=fun q:(ℝ×ℝ)×P => (H.generatorActualTransportEnd ((γ q.2 0,q.1.1 • E q.2 0 0+q.1.2 • E q.2 1 0),L (γ q.2 0))).2
    let A:=fun q:(ℝ×ℝ)×P => F q.1 q.2 0
    let J:=fun q:(ℝ×ℝ)×P => mfderiv RModel STModel (F q.1 q.2) 0 (1:ℝ)
    let d:=fun q:(ℝ×ℝ)×P => H.g (A q) (H.timeDirection (A q)) (K q)
    let α:=fun q:(ℝ×ℝ)×P => H.g (A q) (H.timeDirection (A q)) (J q)/d q
    ∃ ε>0,∀ a:ℝ×ℝ,‖a‖<ε → ∀ x:P,d (a,x)≠0 ∧ 1/2<α (a,x) ∧ α (a,x)<2 ∧ J (a,x)=α (a,x) • K (a,x)

theorem ClassificationInput.other_end_actual_original_finite_tube_atlas_and_its_same_framed_orbits_jointly_realize_the_true_longitudinal_clock_and_true_covariant_disk_rate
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
          H.OwnsRealPositiveClockOnTheseMarkedOrbits γ L E ∧ ∀ z:C,H.OwnsRealRadialScreenDiskRate (γ z) L (E z) (f (m z)) := by
  classical
  let b:=fun x:A => x.val.raw.1
  let k:=fun x:A => x.val.raw.2
  obtain ⟨W,L,a,f,C₀,ha,hf,hC₀,hL,hW,hC,hFib,γ,E,σ,P,hB,hRet,hSt,hDyn,hAt⟩:=H.other_end_actual_original_compact_unit_phase_family_itself_pays_one_finite_tube_atlas_and_both_full_jacobian_prices_for_all_real_marked_orbit_times O D hO hT A hA hU flow hId hFlow hH
  let F:=fun x:A => H.originalMarkedTwoScreenFiber (b x) (k x) (W (b x))
  let C:Set (A×(OriginalHorizonPhase M×OriginalHorizonPhase M)):={u | u.2∈F u.1}
  let m:=fun z:C => z.val.1
  let B:=fun z:C => b (m z)
  let U:=fun z:C => z.val.2.1.raw.2
  let V:=fun z:C => z.val.2.2.raw.2
  let lam:=fun q:M => -(H.g q (W q))
  let _ : CompactSpace C:=isCompact_iff_compactSpace.mp hC
  have hB₀ (z:C):γ z 0=B z:=((hRet z).2.2 0).1.trans (congrArg B (hRet z).2.1)
  have hγ₀:Continuous (fun z:C => γ z 0):=hB.congr (fun z => (hB₀ z).symm)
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
  have hPrimary:=H.other_end_actual_original_compact_marked_ordinary_horizon_supplies_a_single_native_disk_with_true_clock_bounded_away_from_zero γ L E lam hγ₀ (fun z => (hRet z).1.continuousAt) (fun z => hHγ z 0)
    (fun z => Eventually.of_forall (fun s => (hHγ z s).1)) (fun z => hSlot z 0)
    (fun z => by rw [hB₀ z]; exact hSt z) (fun z j hj => ⟨(hDyn z 0 j hj).1,(hDyn z 0 j hj).2.1⟩)
  refine ⟨W,L,a,f,C₀,ha,hf,hC₀,hL,hW,hC,hFib,γ,E,σ,P,hB,hRet,hSt,hDyn,hAt,hPrimary,?_⟩
  intro z
  let j:=γ z 0
  have hR:H.OwnsRealRadialScreenDiskRate (γ z) L (E z) (H.realOrdinaryKappaRead lam j j (L j)):=
    H.other_end_actual_real_radial_parallel_null_vector_has_the_identical_central_clock_rate_on_an_original_ordinary_physical_screen_disk
      (γ z) (hRet z).1 L (E z) lam (hHγ z) (fun s => ⟨(hSlot z s).1,(hSlot z s).2.1.ne,(hSlot z s).2.2⟩)
      (fun s p hs => ⟨(hDyn z s p hs).1,(hDyn z s p hs).2.1⟩)
  have hρ:= (hDyn z 0 j (mem_extChartAt_source _)).2.2
  have he:H.realOrdinaryKappaRead lam j j (L j)=f (m z):=hρ.trans (congrArg (fun x:C => f (m x)) (hRet z).2.1)
  exact (congrArg (H.OwnsRealRadialScreenDiskRate (γ z) L (E z)) he).mp hR
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_original_finite_tube_atlas_and_its_same_framed_orbits_jointly_realize_the_true_longitudinal_clock_and_true_covariant_disk_rate
