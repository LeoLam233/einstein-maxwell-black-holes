import TOD6_OTHER_END_ACTUAL_ONE_AND_THE_SAME_ORIGINAL_COMPACT_MARKED_FRAME_CARRIER_REALIZES_THE_BOUNDED_NONAFFINITY_EVERY_TRANSPORTED_SCREEN_AND_THE_ORIGINAL_AUTONOMOUS_EQUATION_SIMULTANEOUSLY
import TOD6_OTHER_END_ACTUAL_THE_SAME_ORIGINAL_COMPACT_MARKED_FRAME_BUNDLE_CONTAINS_THE_ENTIRE_REAL_SMOOTH_OBSERVER_NORMALIZED_ORBIT_AND_EVERY_TRUE_MOVING_SCREEN_FRAME_WITH_ITS_AUTONOMOUS_JETS_R4
import TOD6_OTHER_END_ACTUAL_THE_ENTIRE_GENUINE_COMPACT_TWO_SCREEN_FRAME_CARRIER_HAS_CONTINUOUS_MARKED_STATE_READS_IN_EACH_ORIGINAL_CHART_WITHOUT_CHOOSING_ANY_FRAME_TRIVIALIZATION_R2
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

theorem ClassificationInput.other_end_actual_the_original_compact_priced_frame_carrier_contains_the_literal_marked_state_at_every_true_orbit_time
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
          ∀ z:C,∀ s:ℝ,∀ j:M,γ z s∈(extChartAt STModel j).source →
            let X:=writtenOriginalMarkedFrame (γ z) L (E z) j
            let G:=originalMarkedFrameField (coordTensor H.g j) (horizonFrameWrittenCovector lam j)
            HasDerivAt X (G (X s)) s ∧ ContDiffAt ℝ ∞ G (X s) ∧
              H.realOrdinaryKappaRead lam j (γ z s) (L (γ z s))=f (m (σ z s)) := by
  classical
  let b:=fun x:A => x.val.raw.1
  let k:=fun x:A => x.val.raw.2
  have hOwn:=H.other_end_actual_original_compact_ordinary_unit_flow_has_its_own_physical_all_real_normalized_orthonormal_frame_dynamics O D hO hT A hA hU flow hId hFlow hH
  obtain ⟨W,L,a,f,C₀,ha,hf,hC₀,hW,hL,hRead,hC,hFib,hDyn⟩:=H.other_end_actual_the_bounded_compact_clock_and_all_moving_true_screens_are_paid_by_the_same_physical_observer_and_fiber O D A hA hU flow hOwn
  let F:=fun x:A => H.originalMarkedTwoScreenFiber (b x) (k x) (W (b x))
  let C:Set (A×(OriginalHorizonPhase M×OriginalHorizonPhase M)):={u | u.2∈F u.1}
  let m:=fun z:C => z.val.1
  let u:=fun z:C => z.val.2.1
  let v:=fun z:C => z.val.2.2
  let B:=fun z:C => b (m z)
  let lam:=fun q:M => -(H.g q (W q))
  have hm:Continuous m:=continuous_fst.comp continuous_subtype_val
  have hu:Continuous u:=continuous_snd.fst.comp continuous_subtype_val
  have hv:Continuous v:=continuous_snd.snd.comp continuous_subtype_val
  have hB:Continuous B:=original_horizon_phase_base_continuous.comp (continuous_subtype_val.comp hm)
  have hOne (z:C):∃ (β:ℝ→M) (E:Fin 2→ℝ→SpaceTimeModel) (σ:ℝ→C) (P:ℝ→ℝ),
      Continuous β ∧ β 0=B z ∧ E 0 0=(u z).raw.2 ∧ E 1 0=(v z).raw.2 ∧ σ 0=z ∧
      (∀ s:ℝ,β s=B (σ s) ∧ E 0 s=(u (σ s)).raw.2 ∧ E 1 s=(v (σ s)).raw.2 ∧ HasDerivAt P (f (m (σ s))) s) ∧
      ∀ s:ℝ,∀ j:M,β s∈(extChartAt STModel j).source →
        let Z:=writtenOriginalMarkedFrame β L E j
        let G:=originalMarkedFrameField (coordTensor H.g j) (horizonFrameWrittenCovector lam j)
        HasDerivAt Z (G (Z s)) s ∧ ContDiffAt ℝ ∞ G (Z s) ∧ H.realOrdinaryKappaRead lam j (β s) (L (β s))=f (m (σ s)) := by
    obtain ⟨ψ,hψ,_,_,hβ,hβ₀,_,κ,Q,_,hMatch,hP,hAll⟩:=hDyn (m z)
    let y:=fun s:ℝ => flow (m z) (ψ s)
    let β:=fun s:ℝ => b (y s)
    let e:Fin 2→TVec (β 0):=![(u z).raw.2,(v z).raw.2]
    have he₀:e 0=(u z).raw.2:=rfl
    have he₁:e 1=(v z).raw.2:=rfl
    have hy₀:y 0=m z:=by simp only [y,hψ,hId]
    have hFiber: ((⟨(β 0,e 0)⟩,⟨(β 0,e 1)⟩):OriginalHorizonPhase M×OriginalHorizonPhase M)∈F (y 0):=by
      have h₁: (⟨(β 0,e 0)⟩:OriginalHorizonPhase M)=u z := congrArg OriginalHorizonPhase.mk (Prod.ext (hβ₀.trans z.property.1.symm) he₀)
      have h₂: (⟨(β 0,e 1)⟩:OriginalHorizonPhase M)=v z := congrArg OriginalHorizonPhase.mk (Prod.ext (hβ₀.trans z.property.2.1.symm) he₁)
      rw [hy₀,h₁,h₂]
      exact z.property
    obtain ⟨E,hE,hF,hJ⟩:=hAll e hFiber
    let σ:=fun s:ℝ => (⟨(y s,(⟨(β s,E 0 s)⟩,⟨(β s,E 1 s)⟩)),hF s⟩:C)
    have hσ:σ 0=z:=by
      apply Subtype.ext
      apply Prod.ext hy₀
      exact Prod.ext (congrArg OriginalHorizonPhase.mk (Prod.ext (hβ₀.trans z.property.1.symm) ((hE 0).trans he₀)))
        (congrArg OriginalHorizonPhase.mk (Prod.ext (hβ₀.trans z.property.2.1.symm) ((hE 1).trans he₁)))
    exact ⟨β,E,σ,Q,hβ,hβ₀,(hE 0).trans he₀,(hE 1).trans he₁,hσ,
      fun s => ⟨rfl,rfl,rfl,(hP s).congr_deriv (hMatch s)⟩,
      fun s j hj => ⟨(hJ s j hj).1,(hJ s j hj).2.1,hRead (y s) j hj⟩⟩
  choose γ E σ P hγ using hOne
  refine ⟨W,L,a,f,C₀,ha,hf,hC₀,hL,hW,hC,?_,γ,E,σ,P,hB,?_,?_,?_⟩
  · intro x
    obtain ⟨e,he⟩:=hFib x
    exact ⟨⟨(x,e),he⟩,rfl⟩
  · intro z
    exact ⟨(hγ z).1,(hγ z).2.2.2.2.1,(hγ z).2.2.2.2.2.1⟩
  · intro z
    have hr:=H.other_end_actual_native_compact_marked_state_is_read_continuously_with_its_true_positive_screen_clock
      (fun y:C => (m y).val) u v (continuous_subtype_val.comp hm) hu hv (fun y:C => a (m y)) (ha.comp hm)
      (fun y:C => y.property.1) (fun y:C => y.property.2.1) z (B z) (mem_extChartAt_source _)
    apply hr.congr_of_eventuallyEq
    filter_upwards [] with y
    unfold writtenOriginalMarkedFrame
    rw [(hγ y).2.1,(hγ y).2.2.1,(hγ y).2.2.2.1,(hL (m y)).2.1]
  · exact fun z => (hγ z).2.2.2.2.2.2

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_the_original_compact_priced_frame_carrier_contains_the_literal_marked_state_at_every_true_orbit_time
