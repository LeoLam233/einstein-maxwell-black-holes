import TOD6_OTHER_END_ACTUAL_THE_VERY_SAME_RAW_ALL_TIME_TUBE_ATLAS_FRAME_ORBITS_HAVE_THEIR_OWN_PHYSICAL_CLOCK_BETWEEN_ONE_HALF_AND_TWO_AND_THE_SAME_BOUNDED_COVARIANT_DISK_RATE_AS_THE_AFFINE_PRIMITIVE
import TOD6_OTHER_END_ACTUAL_THE_SAME_STRICTLY_POSITIVE_PHYSICAL_DISK_CLOCK_OF_A_COMPACT_FRAME_FAMILY_CONTROLS_THE_GENUINE_TIME_DERIVATIVE_AT_EVERY_REAL_TIME_WITH_THE_ORIGINAL_RADIUS_UNCHANGED_R3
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

theorem ClassificationInput.other_end_actual_raw_original_unit_null_flow_supplies_the_same_genuine_positive_first_disk_clock_on_a_single_radius_at_every_real_original_marked_time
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
          H.OwnsOriginalPositiveClockThroughoutEveryRealTubeTime γ L E ∧ ∀ z:C,H.OwnsRealRadialScreenDiskRate (γ z) L (E z) (f (m z)) := by
  classical
  let b:=fun x:A => x.val.raw.1
  let k:=fun x:A => x.val.raw.2
  obtain ⟨W,L,a,f,C₀,ha,hf,hC₀,hL,hW,hC,hFib,γ,E,σ,P,hB,hRet,hSt,hDyn,hAt,hClock,hRate⟩:=H.other_end_actual_original_finite_tube_atlas_and_its_same_framed_orbits_jointly_realize_the_true_longitudinal_clock_and_true_covariant_disk_rate O D hO hT A hA hU flow hId hFlow hH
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
  refine ⟨W,L,a,f,C₀,ha,hf,hC₀,hL,hW,hC,hFib,γ,E,σ,P,hB,hRet,hSt,hDyn,hAt,?_,hRate⟩
  exact H.other_end_actual_positive_original_disk_clock_and_true_nondegenerate_velocity_survive_all_restarts_at_exactly_the_same_radius
    γ (fun z => (hRet z).1) L W E σ hr (fun z p t ht => ⟨(hDyn z t p ht).1,(hDyn z t p ht).2.1⟩) hClock
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_raw_original_unit_null_flow_supplies_the_same_genuine_positive_first_disk_clock_on_a_single_radius_at_every_real_original_marked_time
