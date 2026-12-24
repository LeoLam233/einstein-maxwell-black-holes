import TOD6_OTHER_END_ACTUAL_THE_COMPLETE_OBSERVER_NORMALIZED_COMPACT_GENERATOR_FLOW_RETAINS_THE_ACTUAL_SMOOTH_FUTURE_OBSERVER_AND_BOTH_PHYSICAL_CLOCKS_R2
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_COMPLETE_OBSERVER_REPARAMETRIZATION_OF_A_TRUE_UNIT_HORIZON_GENERATOR_HAS_ITS_OWN_CONTINUOUS_PHYSICAL_KAPPA_AND_ONE_PRIMITIVE_FOR_ALL_NATIVE_FRAME_CHARTS_R4
import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_NORMALIZED_NULL_GENERATOR_WITH_ITS_REAL_CONNECTION_RATE_TRANSPORTS_EVERY_INITIAL_ORTHONORMAL_SCREEN_PAIR_FOR_ALL_TIME_AND_RETAINS_ITS_NATIVE_RADICAL_DERIVATIVE
open Set Filter Function
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

variable [MeasurableSpace M] [BorelSpace M]
/-- All physical slots used by the ruled moving screen construction lie
on the very same realized original orbit. The initial orthonormal pair
can be chosen freely in its actual screen. -/
def ClassificationInput.OwnsOrdinaryPhysicalFrameFlow
    (H:ClassificationInput (M:=M) (S:=S)) (A:Set (OriginalHorizonPhase M)) (flow:A→ℝ→A) : Prop :=
  let b:=fun x:A => x.val.raw.1
  let k:=fun x:A => x.val.raw.2
  ∃ (W L:(q:M)→TVec q) (a:A→ℝ),Continuous a ∧
    (∀ x:A,FutureTimelike H.g H.timeDirection (b x) (W (b x))) ∧
    (∀ j:M,∀ z∈(extChartAt STModel j).target,ContDiffAt ℝ ∞ (writtenTime W j) z) ∧
    let lam:=fun q:M => -(H.g q (W q))
    (∀ j:M,∀ z∈(extChartAt STModel j).target,ContDiffAt ℝ ∞ (horizonFrameWrittenCovector lam j) z) ∧
    (∀ x:A,0<a x ∧ L (b x)=a x • k x ∧ lam (b x) (L (b x))=1 ∧ H.g (b x) (L (b x)) (L (b x))=0) ∧
    ∀ x:A,∃ ψ:ℝ→ℝ,ψ 0=0 ∧ Surjective ψ ∧ (∀ s:ℝ,HasDerivAt ψ (a (flow x (ψ s))) s) ∧
      let β:=fun s:ℝ => b (flow x (ψ s))
      Continuous β ∧ β 0=b x ∧ range β=range (fun s:ℝ => b (flow x s)) ∧
      ∃ κ P:ℝ→ℝ,Continuous κ ∧ (∀ s:ℝ,HasDerivAt P (κ s) s) ∧
        (∀ s:ℝ,∀ j:M,β s∈(extChartAt STModel j).source →
          let v:=fun t:ℝ => chartForward j (β t) (L (β t))
          HasDerivAt ((extChartAt STModel j) ∘ β) (v s) s ∧
          ∃ d:SpaceTimeModel,HasDerivAt v d s ∧
            d+chartGamma (coordTensor H.g j) (extChartAt STModel j (β s)) (v s) (v s)=κ s • v s) ∧
        (∃ e:Fin 2→TVec (β 0),(∀ i,lam (β 0) (e i)=0 ∧ H.g (β 0) (L (β 0)) (e i)=0) ∧
          ∀ i j,H.g (β 0) (e i) (e j)=if i=j then 1 else 0) ∧
        ∀ e:Fin 2→TVec (β 0),(∀ i,lam (β 0) (e i)=0 ∧ H.g (β 0) (L (β 0)) (e i)=0) →
          (∀ i j,H.g (β 0) (e i) (e j)=if i=j then 1 else 0) →
          H.OwnsCompleteOriginalScreenPairFrom β L lam e

theorem ClassificationInput.other_end_actual_original_compact_ordinary_unit_flow_has_its_own_physical_all_real_normalized_orthonormal_frame_dynamics
    [T2Space M] (H:ClassificationInput (M:=M) (S:=S)) (O:(q:M)→TVec q) (B:Set M)
    (hO:∀ p:M,∀ z∈(extChartAt STModel p).target,ContDiffAt ℝ ∞ (writtenTime O p) z)
    (hT:∀ q∈B,H.g q (O q) (O q)<0)
    (A:Set (OriginalHorizonPhase M)) (hA:IsCompact A) (hU:A⊆H.originalAuxUnitNullPhysicalPhase O B)
    (flow:A→ℝ→A) (hId:∀ x:A,flow x 0=x)
    (hFlow:∀ x:A,∀ t:ℝ,H.OriginalNormalizedNullAt O (fun s:ℝ => (flow x s).val.raw) t)
    (hHP:∀ x:A,x.val.raw.1∈H.HplusClosed ∧ x.val.raw.1∈chronoFuture H.g H.timeDirection H.saturatedEnd) :
    H.OwnsOrdinaryPhysicalFrameFlow A flow := by
  let b:=fun x:A => x.val.raw.1
  let k:=fun x:A => x.val.raw.2
  obtain ⟨W,L,a,hF,hW,ha,hL,hDual,hMetric,hOrbit⟩:=
    H.other_end_actual_original_compact_generator_pays_its_own_observer_dual_speed_and_complete_normalized_clock
      O B A hA hU flow hId hFlow hHP
  let lam:=fun q:M => -(H.g q (W q))
  have hone (x:A) : lam (b x) (L (b x))=1 := (hMetric x).2.2
  refine ⟨W,L,a,ha,hF,hW,hDual,fun x => ⟨(hL x).1,(hL x).2,hone x,(hMetric x).1⟩,?_⟩
  intro x
  let y:=flow x
  let c:=fun t:ℝ => (y t).val.raw
  have hprod (t:ℝ) : a (y t) * lam (c t).1 (c t).2=1 := by
    calc
      _ = lam (b (y t)) (a (y t) • k (y t)) := ((lam (b (y t))).map_smul (a (y t)) (k (y t))).symm
      _ = lam (b (y t)) (L (b (y t))) := congrArg (lam (b (y t))) (hL (y t)).2.symm
      _ = 1 := hone (y t)
  have hLeg (t:ℝ) : lam (c t).1 (c t).2≠0 := by
    intro hh
    have h:=hprod t
    rw [hh,mul_zero] at h
    exact zero_ne_one h
  have hinv (t:ℝ) : a (y t)=(lam (c t).1 (c t).2)⁻¹ := by
    have hs : a (y t)=1/lam (c t).1 (c t).2 := (eq_div_iff (hLeg t)).2 (hprod t)
    simpa only [one_div] using hs
  obtain ⟨ψ,_,hψ₀,hOnto,hD,hβ,h₀,hRange,_⟩:=hOrbit x
  let β:=fun s:ℝ => b (y (ψ s))
  obtain ⟨κ,P,hκ,hP,hRad⟩:=H.other_end_actual_reparametrized_full_raw_unit_generator_produces_its_physical_continuous_kappa_and_primitive_in_every_original_chart
    O B hO hT c (hFlow x) (fun t => hU (y t).property) lam hDual hLeg L ψ
    (fun s => (hinv (ψ s)) ▸ hD s) (fun t => (hL (y t)).2.trans (congrArg (fun r:ℝ => r • (c t).2) (hinv t)))
  refine ⟨ψ,hψ₀,hOnto,hD,hβ,h₀,hRange,κ,P,hκ,hP,hRad,?_⟩
  exact H.other_end_actual_all_time_physical_screen_frame_from_the_original_generator_rate_and_smooth_dual β hβ L lam hDual κ P hP
    (fun s => hone (y (ψ s))) (fun s => (hMetric (y (ψ s))).1) hRad

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_original_compact_ordinary_unit_flow_has_its_own_physical_all_real_normalized_orthonormal_frame_dynamics
