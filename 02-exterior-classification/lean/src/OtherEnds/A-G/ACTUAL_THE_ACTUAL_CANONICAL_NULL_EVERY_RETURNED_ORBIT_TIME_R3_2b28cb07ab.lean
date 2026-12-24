import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_PAST_TRANSVERSE_USED_IN_THIS_VERY_SECOND_EXPONENTIAL_SATISFIES_THE_UNIT_NULL_PAIR_AND_BOTH_SCREEN_ORTHOGONALITIES_ON_ONE_DISK_FOR_ALL_ORIGINAL_FRAMES_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1950000
set_option maxRecDepth 4500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- No price, initial clock or time-column continuity is postulated.
All are recovered on one true disk from the physical initial states and
their own complete observer-normalized, marked equations. -/
def ClassificationInput.OwnsTrueOriginalTransverseAtAllMarkedTimes
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} (γ:P→ℝ→M)
    (L W:(q:M)→TVec q) (E:P→Fin 2→ℝ→SpaceTimeModel) : Prop :=
  ∃ δ>0,∀ a:ℝ×ℝ,‖a‖<δ → ∀ y:P,∀ s:ℝ,
    let q:=H.originalMarkedOrbitDisk (γ y) (E y) a s
    let k:=H.originalMarkedOrbitRadial (γ y) L (E y) (a,s)
    let N:=H.originalMarkedOrbitTransverse (γ y) L W (E y) (a,s)
    let X:=mfderiv 𝓘(ℝ,ℝ×ℝ) STModel (fun b:ℝ×ℝ => H.originalMarkedOrbitDisk (γ y) (E y) b s) a
    H.g q k k=0 ∧ H.g q k (H.timeDirection q)<0 ∧ (∀ d:ℝ×ℝ,H.g q k (X d)=0) ∧
      H.g q k N=1 ∧ H.g q (X (1,0)) N=0 ∧ H.g q (X (0,1)) N=0 ∧ H.g q N N=0 ∧ H.g q N (H.timeDirection q)>0

theorem ClassificationInput.other_end_actual_the_true_transverse_and_spatial_jets_at_all_times_are_paid_by_the_same_uniform_physical_reset_disk
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} (γ:P→ℝ→M)
    (L W:(q:M)→TVec q) (E:P→Fin 2→ℝ→SpaceTimeModel) (σ:P→ℝ→P)
    (hR:∀ z:P,∀ s:ℝ,γ z s=γ (σ z s) 0 ∧ ∀ i:Fin 2,E z i s=E (σ z s) i 0)
    (h:H.OwnsTrueOriginalZeroDiskTransverse γ L W E) :
    H.OwnsTrueOriginalTransverseAtAllMarkedTimes γ L W E:=by
  obtain ⟨δ,hδ,hD⟩:=h
  refine ⟨δ,hδ,?_⟩
  intro a ha z s
  let y:=σ z s
  have hC:=hD a ha y
  have hb:γ z s=γ y 0:=(hR z s).1
  have he:∀ i:Fin 2,E z i s=E y i 0:=(hR z s).2
  let predicate:=fun (p:M) (u v:SpaceTimeModel) =>
    let B:=fun d:ℝ×ℝ => H.actualExpBase (p,genuineScreenDiskLaunch u v d)
    let q:=B a
    let k:=(H.generatorActualTransportEnd ((p,genuineScreenDiskLaunch u v a),L p)).2
    let X:=mfderiv 𝓘(ℝ,ℝ×ℝ) STModel B a
    let N:=H.originalHorizonPhysicalTransverse q k (X (1,0)) (X (0,1)) (W q)
    H.g q k k=0 ∧ H.g q k (H.timeDirection q)<0 ∧ (∀ d:ℝ×ℝ,H.g q k (X d)=0) ∧
      H.g q k N=1 ∧ H.g q (X (1,0)) N=0 ∧ H.g q (X (0,1)) N=0 ∧ H.g q N N=0 ∧ H.g q N (H.timeDirection q)>0
  change predicate (γ z s) (E z 0 s) (E z 1 s)
  have hw:predicate (γ y 0) (E y 0 0) (E y 1 0):=hC
  exact (congrArg (fun q:M => predicate q (E z 0 s) (E z 1 s)) hb).mpr
    ((congrArg₂ (predicate (γ y 0)) (he 0) (he 1)).mpr hw)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_the_true_transverse_and_spatial_jets_at_all_times_are_paid_by_the_same_uniform_physical_reset_disk
