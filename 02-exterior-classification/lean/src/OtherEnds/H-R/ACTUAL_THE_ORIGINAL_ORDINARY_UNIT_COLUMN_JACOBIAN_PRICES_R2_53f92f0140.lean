import TOD6_OTHER_END_ACTUAL_ON_THE_ONE_ORIGINAL_COMPACT_FRAME_CARRIER_EVERY_PHYSICAL_TIME_HAS_ITS_OWN_EXACT_RETURNED_MARKED_STATE_THE_SAME_CLOCK_PRICE_AND_THE_SAME_TRUE_ODE
import TOD6_OTHER_END_ACTUAL_THE_SAME_FINITE_ATLAS_AND_POSITIVE_SLAB_OF_THE_ACTUAL_COMPACT_MARKED_FAMILY_WORK_AT_EVERY_REAL_TIME_OF_ITS_TRUE_COMPLETE_ORBITS_BY_RESTARTING_AT_THE_RETURNED_PHYSICAL_FRAME_R2
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_COMPACT_FIBER_OF_TWO_PHYSICAL_SCREENS_PAYS_ALL_ORIGINAL_NULL_FRAME_COLUMNS_AND_THE_NONDEGENERATE_OBSERVER_PAIRING_AFTER_ITS_TRUE_POSITIVE_CLOCK_RESCALE_R2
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

def ClassificationInput.OwnsActualAllTimeOriginalTubeAtlas
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} (γ:P→ℝ→M)
    (L W:(q:M)→TVec q) (E:P→Fin 2→ℝ→SpaceTimeModel) : Prop :=
    ∃ I:Finset P,∃ δ a C:ℝ,0<δ ∧ 0<a ∧ 0<C ∧ ∀ w:ℝ×(ℝ×ℝ),‖w‖<δ → ∀ y:P,∀ s:ℝ,∃ x∈I,
      let e:=extChartAt STModel (γ x 0)
      let Ψ:=H.originalMarkedOrbitTube (γ y) L W (E y)
      let z:OriginalGeneratorTubeParameters:=(w.1,(w.2,s))
      ((∀ᶠ v in 𝓝 z,Ψ v∈e.source) ∧ ContDiffAt ℝ (1+1) (e ∘ Ψ) z) ∧
        ∀ v:OriginalGeneratorTubeParameters,‖v‖=1 → a≤‖fderiv ℝ (e ∘ Ψ) z v‖ ∧ ‖fderiv ℝ (e ∘ Ψ) z v‖≤C

theorem ClassificationInput.other_end_actual_original_compact_unit_phase_family_itself_pays_one_finite_tube_atlas_and_both_full_jacobian_prices_for_all_real_marked_orbit_times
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
              H.realOrdinaryKappaRead lam j (γ z s) (L (γ z s))=f (m (σ z s))) ∧ H.OwnsActualAllTimeOriginalTubeAtlas γ L W E := by
  classical
  let b:=fun x:A => x.val.raw.1
  let k:=fun x:A => x.val.raw.2
  obtain ⟨W,L,a,f,C₀,ha,hf,hC₀,hL,hW,hC,hFib,γ,E,σ,P,hB,hRet,hSt,hDyn⟩:=H.other_end_actual_the_original_compact_priced_frame_carrier_contains_the_literal_marked_state_at_every_true_orbit_time O D hO hT A hA hU flow hId hFlow hH
  let F:=fun x:A => H.originalMarkedTwoScreenFiber (b x) (k x) (W (b x))
  let C:Set (A×(OriginalHorizonPhase M×OriginalHorizonPhase M)):={u | u.2∈F u.1}
  let m:=fun z:C => z.val.1
  let B:=fun z:C => b (m z)
  let U:=fun z:C => z.val.2.1.raw.2
  let V:=fun z:C => z.val.2.2.raw.2
  let lam:=fun q:M => -(H.g q (W q))
  refine ⟨W,L,a,f,C₀,ha,hf,hC₀,hL,hW,hC,hFib,γ,E,σ,P,hB,hRet,hSt,hDyn,?_⟩
  let _ : CompactSpace C:=isCompact_iff_compactSpace.mp hC
  by_cases hNE:Nonempty C
  · let _ : Nonempty C:=hNE
    have h0 (z:C):γ z 0=B z ∧ E z 0 0=U z ∧ E z 1 0=V z:=by
      obtain ⟨_,hh,zret⟩:=hRet z
      obtain ⟨hq,hx,hy,_⟩:=zret 0
      exact ⟨hq.trans (congrArg B hh),hx.trans (congrArg U hh),hy.trans (congrArg V hh)⟩
    have hb:Continuous (fun z:C => γ z 0):=hB.congr (fun z => (h0 z).1.symm)
    have hr(z:C)(s:ℝ):γ z s=γ (σ z s) 0 ∧ ∀ i:Fin 2,E z i s=E (σ z s) i 0:=by
      obtain ⟨hb',hU',hV',_⟩:=(hRet z).2.2 s
      refine ⟨hb'.trans (h0 _).1.symm,?_⟩
      intro i
      fin_cases i
      · exact hU'.trans (h0 _).2.1.symm
      · exact hV'.trans (h0 _).2.2.symm
    have hSlot(z:C):LightScreen (H.g (γ z 0)) (L (γ z 0)) (E z 0 0) (E z 1 0) ∧
        H.g (γ z 0) (L (γ z 0)) (L (γ z 0))=0 ∧ H.g (γ z 0) (L (γ z 0)) (W (γ z 0))≠0 ∧
        H.g (γ z 0) (L (γ z 0)) (H.timeDirection (γ z 0))<0:=by
      let x:=m z
      rw [(h0 z).1,(h0 z).2.1,(h0 z).2.2]
      exact H.other_end_actual_same_positive_original_null_scale_and_both_marked_fiber_vectors_pay_real_screen_and_observer_slots
        (B z) (k x) (L (B z)) (W (B z)) (a x) (hL x).1 (hL x).2.1 (hU x.property).2.2.1
        (H.original_aux_unit_null_physical_phase_future O D x.val (hU x.property)).2 (hL x).2.2.1 z.val.2 z.property
    exact H.other_end_actual_one_compact_original_marked_atlas_gives_the_same_radius_and_full_tube_jacobian_prices_at_all_real_times_of_every_generator γ (fun z => (hRet z).1) hb L W E σ hr hW
      (fun z => (hSlot z).1) (fun z => (hSlot z).2.1) (fun z => (hSlot z).2.2.1) (fun z => (hSlot z).2.2.2)
      (fun z => by rw [(h0 z).1]; exact hSt z) (fun z j t ht => ⟨(hDyn z t j ht).1,(hDyn z t j ht).2.1⟩)
  · refine ⟨∅,1,1,1,by norm_num,by norm_num,by norm_num,?_⟩
    intro _ _ z
    exact (hNE ⟨z⟩).elim
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_original_compact_unit_phase_family_itself_pays_one_finite_tube_atlas_and_both_full_jacobian_prices_for_all_real_marked_orbit_times
