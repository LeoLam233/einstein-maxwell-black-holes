import TOD6_OTHER_END_ACTUAL_ONE_AND_THE_SAME_ORIGINAL_COMPACT_MARKED_FRAME_CARRIER_REALIZES_THE_BOUNDED_NONAFFINITY_EVERY_TRANSPORTED_SCREEN_AND_THE_ORIGINAL_AUTONOMOUS_EQUATION_SIMULTANEOUSLY
import TOD6_OTHER_END_ACTUAL_THE_VERY_SAME_ORIGINAL_MARKED_GENERATOR_NONAFFINITY_IS_THE_COVARIANT_TIME_RATE_OF_ITS_PARALLEL_NULL_VECTOR_AT_EVERY_POINT_OF_AN_ACTUAL_PHYSICAL_FIRST_SCREEN_DISK_R3
import TOD6_OTHER_END_ACTUAL_THE_RAW_ORIGINAL_ORDINARY_MINIMAL_UNIT_COMPONENT_ACTUALLY_PRODUCES_ONE_COMPACT_FAMILY_OF_ALL_MOVING_SCREENS_WITH_CONTINUOUS_CENTRAL_LABELS_AND_THE_TRUE_JOINT_FRAME_EQUATION_R3
open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 7000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable [MeasurableSpace M] [BorelSpace M]

def ClassificationInput.OwnsRealRadialScreenDiskRate (H:ClassificationInput (M:=M) (S:=S))
    (γ:ℝ→M) (L:(a:M)→TVec a) (E:Fin 2→ℝ→SpaceTimeModel) (ρ:ℝ) : Prop :=
  let p:=γ 0
  let e:=extChartAt STModel p
  let o:=e p
  ∃ (V:Set M) (D:H.ActualHorizonGraphBox p V) (δ:ℝ),0<δ ∧ ∀ a:ℝ×ℝ,‖a‖<δ →
    let w:=fun t:ℝ => a.1 • E 0 t+a.2 • E 1 t
    let F:=fun q:ℝ×ℝ => H.actualExpBase (γ q.1,q.2 • w q.1)
    let K:=fun q:ℝ×ℝ => (H.generatorActualTransportEnd ((γ q.1,q.2 • w q.1),L (γ q.1))).2
    let j:=fun q:ℝ×ℝ => D.L.symm (e (F q)-o)
    let Y:=fun q:ℝ×ℝ => D.L.symm (chartForward p (F q) (K q))
    let G:=nullFluxBoxMetric (coordTensor H.g p) o D.L
    ∀ r∈Icc (0:ℝ) 1,F (0,r)∈e.source ∧ normCutPullNabla G j Y (0,r) (1,0)=ρ • Y (0,r)

/-- Original marked null phase component. The single compact observable f
controls both the actual full-time affine primitive and the transverse
derivative everywhere on every sufficiently small physical radial disk,
for every initially orthonormal transported frame over that same carrier. -/
theorem ClassificationInput.other_end_actual_every_incoming_ordinary_physical_frame_has_its_true_disk_rate_paid_by_the_one_original_bounded_clock
    [T2Space M] (H:ClassificationInput (M:=M) (S:=S)) (O:(p:M)→TVec p) (D:Set M)
    (hO:∀ j:M,∀ z∈(extChartAt STModel j).target,ContDiffAt ℝ ∞ (writtenTime O j) z) (hT:∀ q∈D,H.g q (O q) (O q)<0)
    (A:Set (OriginalHorizonPhase M)) (hA:IsCompact A) (hU:A⊆H.originalAuxUnitNullPhysicalPhase O D)
    (flow:A→ℝ→A) (hId:∀ x:A,flow x 0=x)
    (hFlow:∀ x:A,∀ s:ℝ,H.OriginalNormalizedNullAt O (fun t:ℝ => (flow x t).val.raw) s)
    (hH:∀ x:A,x.val.raw.1∈H.HplusClosed ∧ x.val.raw.1∈chronoFuture H.g H.timeDirection H.saturatedEnd) :
    let b:=fun x:A => x.val.raw.1
    let k:=fun x:A => x.val.raw.2
    ∃ (W L:(q:M)→TVec q) (a f:A→ℝ) (C:ℝ),Continuous a ∧ Continuous f ∧ 0<C ∧
      (∀ x:A,0<a x ∧ L (b x)=a x • k x ∧ |f x|≤C) ∧
      let F:=fun x:A => H.originalMarkedTwoScreenFiber (b x) (k x) (W (b x))
      IsCompact {z:A×(OriginalHorizonPhase M×OriginalHorizonPhase M) | z.2∈F z.1} ∧ (∀ x:A,(F x).Nonempty) ∧
      ∀ x:A,∃ ψ P:ℝ→ℝ,ψ 0=0 ∧ Surjective ψ ∧ (∀ t:ℝ,HasDerivAt ψ (a (flow x (ψ t))) t) ∧
        let y:=fun s:ℝ => flow x (ψ s)
        let β:=fun s:ℝ => b (y s)
        Continuous β ∧ β 0=b x ∧ (∀ s:ℝ,HasDerivAt P (f (y s)) s) ∧
        ∀ e:Fin 2→TVec (β 0),((⟨(β 0,e 0)⟩,⟨(β 0,e 1)⟩):OriginalHorizonPhase M×OriginalHorizonPhase M)∈F (y 0) →
          ∃ E:Fin 2→ℝ→SpaceTimeModel,(∀ i,E i 0=e i) ∧
            (∀ s:ℝ,((⟨(β s,E 0 s)⟩,⟨(β s,E 1 s)⟩):OriginalHorizonPhase M×OriginalHorizonPhase M)∈F (y s)) ∧
            H.OwnsRealRadialScreenDiskRate β L E (f (y 0)) := by
  let b:=fun x:A => x.val.raw.1
  let k:=fun x:A => x.val.raw.2
  have hOwn:=H.other_end_actual_original_compact_ordinary_unit_flow_has_its_own_physical_all_real_normalized_orthonormal_frame_dynamics O D hO hT A hA hU flow hId hFlow hH
  obtain ⟨W,L,a,f,C,ha,hf,hC,_,hScale,hRead,hComp,hAll,hDyn⟩:=H.other_end_actual_the_bounded_compact_clock_and_all_moving_true_screens_are_paid_by_the_same_physical_observer_and_fiber O D A hA hU flow hOwn
  let lam:=fun q:M => -(H.g q (W q))
  refine ⟨W,L,a,f,C,ha,hf,hC,fun x => ⟨(hScale x).1,(hScale x).2.1,(hScale x).2.2.2⟩,hComp,hAll,?_⟩
  intro x
  obtain ⟨ψ,hψ,hOnto,hCl,hβ,hβ₀,_,κ,P,_,hρ,hP,hAllE⟩:=hDyn x
  let y:=fun s:ℝ => flow x (ψ s)
  let β:=fun s:ℝ => b (y s)
  refine ⟨ψ,P,hψ,hOnto,hCl,hβ,hβ₀,fun s => (hP s).congr_deriv (hρ s),?_⟩
  intro e he
  obtain ⟨E,hE,hFiber,hJ⟩:=hAllE e he
  have hSlot (s:ℝ):let q:=β s
      H.g q (L q) (L q)=0 ∧ H.g q (L q) (H.timeDirection q)≠0 ∧ H.g q (L q) (E 0 s)=0 ∧ H.g q (L q) (E 1 s)=0 := by
    let z:=y s
    let q:=b z
    let A₀:=H.g q
    have scale (v:TVec q) : A₀ (a z • k z) v=(a z)*A₀ (k z) v := by
      exact ((actualMetric_symmetry H.g H.lorentz q) _ _).trans (((A₀ v).map_smul (a z) (k z)).trans (congrArg (fun t:ℝ => a z*t) ((actualMetric_symmetry H.g H.lorentz q) _ _)))
    have hL (v:TVec q):A₀ (L q) v=a z * A₀ (k z) v:=(congrArg (fun u:TVec q => A₀ u v) (hScale z).2.1).trans (scale v)
    have hk:A₀ (k z) (k z)=0:=(hU z.property).2.2.1
    have hkL:A₀ (k z) (L q)=0:=by
      calc
        _ = A₀ (k z) (a z • k z):=congrArg (A₀ (k z)) (hScale z).2.1
        _ = (a z)*A₀ (k z) (k z):=(A₀ (k z)).map_smul _ _
        _ = 0:=by rw [hk,mul_zero]
    have hPast:=H.original_aux_unit_null_physical_phase_future O D z.val (hU z.property)
    refine ⟨(hL _).trans (by rw [hkL,mul_zero]),(hL _).trans_ne (mul_ne_zero (hScale z).1.ne' hPast.2.ne),?_,?_⟩
    · exact (hL _).trans (congrArg (fun t:ℝ => a z*t) (hFiber s).2.2.2.2.1 |>.trans (mul_zero _))
    · exact (hL _).trans (congrArg (fun t:ℝ => a z*t) (hFiber s).2.2.2.2.2.1 |>.trans (mul_zero _))
  have hD:H.OwnsRealRadialScreenDiskRate β L E (H.realOrdinaryKappaRead lam (β 0) (β 0) (L (β 0))):=
    H.other_end_actual_real_radial_parallel_null_vector_has_the_identical_central_clock_rate_on_an_original_ordinary_physical_screen_disk β hβ L E lam (fun s => hH (y s)) hSlot (fun s j hj => ⟨(hJ s j hj).1,(hJ s j hj).2.1⟩)
  exact ⟨E,hE,hFiber,(congrArg (H.OwnsRealRadialScreenDiskRate β L E) (hRead (y 0) (β 0) (mem_extChartAt_source _))).mp hD⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_every_incoming_ordinary_physical_frame_has_its_true_disk_rate_paid_by_the_one_original_bounded_clock
