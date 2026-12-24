import TOD6_OTHER_END_ACTUAL_THE_RAW_ORDINARY_UNIT_NULL_FLOW_AND_ITS_OWN_BOUNDED_AFFINE_PRIMITIVE_JOINTLY_PAY_ONE_GENUINE_FINITE_CHART_RADIUS_FOR_THE_COVARIANT_TIME_RATE_ON_EVERY_ENTIRE_FIRST_RADIAL_FLIGHT_R5
import TOD6_OTHER_END_ACTUAL_THE_SAME_INTRINSIC_TUBE_SCALAR_OBEYS_THE_QUADRATIC_C30R_AFFINE_CANCELLATION_PRICE_WITH_ITS_GENUINE_POSITIVE_RADICAL_CLOCK_AND_ITS_OWN_BOUNDED_NONAFFINITY_ON_ONE_CLOSED_DISK_R4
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

theorem ClassificationInput.other_end_actual_raw_compact_ordinary_phase_owns_the_true_C30R_quadratic_GSS_price_with_its_same_finite_atlas_returned_marks_and_primitive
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
          H.OwnsOriginalPositiveClockThroughoutEveryRealTubeTime γ L E ∧ H.OwnsTrueOriginalTransverseAtAllMarkedTimes γ L W E ∧ (∀ z:C,Continuous (σ z)) ∧ H.OwnsUniformFiniteChartRadialRate γ L E lam ∧ H.OwnsC30RIntrinsicQuadraticGSS γ L W E (fun z:C => f (m z)) := by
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
  have hSlot(z:C):LightScreen (H.g (γ z 0)) (L (γ z 0)) (E z 0 0) (E z 1 0) ∧
      H.g (γ z 0) (L (γ z 0)) (L (γ z 0))=0 ∧ H.g (γ z 0) (L (γ z 0)) (W (γ z 0))≠0 ∧
      H.g (γ z 0) (L (γ z 0)) (H.timeDirection (γ z 0))<0:=by
    let x:=m z
    rw [(h0 z).1,(h0 z).2.1,(h0 z).2.2]
    exact H.other_end_actual_same_positive_original_null_scale_and_both_marked_fiber_vectors_pay_real_screen_and_observer_slots
      (B z) (k x) (L (B z)) (W (B z)) (a x) (hL x).1 (hL x).2.1 (hU x.property).2.2.1
      (H.original_aux_unit_null_physical_phase_future O D x.val (hU x.property)).2 (hL x).2.2.1 z.val.2 z.property
  let _ : CompactSpace C:=isCompact_iff_compactSpace.mp hC
  have hb:Continuous (fun z:C => γ z 0):=hB.congr (fun z => (h0 z).1.symm)
  let lam:=fun q:M => -(H.g q (W q))
  have hRead(z:C)(p:M)(hp:γ z 0∈(extChartAt STModel p).source):H.realOrdinaryKappaRead lam p (γ z 0) (L (γ z 0))=f (m z):=
    (hDyn z 0 p hp).2.2.trans (congrArg (fun v:C => f (m v)) (hRet z).2.1)
  have hLinear:=H.other_end_actual_uniform_intrinsic_zero_height_value_and_true_linear_jet_of_the_same_physical_tube_follow_from_its_own_atlas_clock_transverse_and_curvature
    γ L W E lam (fun z:C => f (m z)) hRate hRead hAt hClock hN
  refine ⟨W,L,a,f,C₀,ha,hf,hC₀,hL,hW,hC,hFib,γ,E,σ,P,hB,hRet,hSt,hDyn,hAt,hClock,hN,hσ,hRate,?_⟩
  exact H.other_end_actual_coherent_uniform_physical_first_jet_and_true_intrinsic_radial_hessian_pay_the_quadratic_C30R_metric_price_on_one_closed_disk
    γ (fun z => (hRet z).1) hb L W E (fun z:C => f (m z)) hW (fun z => (hSlot z).1) (fun z => (hSlot z).2.2.1)
    (fun z => by rw [(h0 z).1];exact hSt z) (fun z p t ht => ⟨(hDyn z t p ht).1,(hDyn z t p ht).2.1⟩) hLinear
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_raw_compact_ordinary_phase_owns_the_true_C30R_quadratic_GSS_price_with_its_same_finite_atlas_returned_marks_and_primitive
