import TOD6_OTHER_END_ACTUAL_TWO_ORDINARY_PHYSICAL_HORIZON_EVENTS_WITH_THE_SAME_TRUE_LABEL_IN_ONE_SMALL_ROOM_LIE_ON_ONE_ACTUAL_UNBROKEN_NONNULL_GENERATOR_ARC_WITH_BOTH_ORIGINAL_ENDPOINTS_AND_NO_INTERMEDIATE_SHEET_SWITCH_R3
import Mathlib.Topology.Connected.Clopen
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

inductive OriginalTrueOrdinaryGeneratorChain (H:ClassificationInput (M:=M) (S:=S)) : M→M→Prop where
  | stay (x:M) : OriginalTrueOrdinaryGeneratorChain H x x
  | segment (c:ℝ→M) (a b:ℝ)
      (real:∀t∈uIcc a b,c t∈H.HplusClosed ∧ MDifferentiableAt RModel STModel c t ∧
        velocity c t≠0 ∧ H.g (c t) (velocity c t) (velocity c t)=0):
      OriginalTrueOrdinaryGeneratorChain H (c a) (c b)
  | reverse {a b:M} : OriginalTrueOrdinaryGeneratorChain H a b→OriginalTrueOrdinaryGeneratorChain H b a
  | append {a b d:M} : OriginalTrueOrdinaryGeneratorChain H a b→OriginalTrueOrdinaryGeneratorChain H b d→OriginalTrueOrdinaryGeneratorChain H a d

theorem an_actual_continuous_horizon_path_with_locally_fixed_true_screen_labels_lies_on_one_finite_chain_of_genuine_physical_nonzero_null_segments
    (H:ClassificationInput (M:=M) (S:=S)) {I:Type*} [TopologicalSpace I] [PreconnectedSpace I]
    (Z:I→M) (zc:Continuous Z) (face:∀a,Z a∈H.HplusClosed)
    (same:∀a,∃A:OriginalActualOrdinaryNullLeafRoom H (Z a),∀ᶠ b in 𝓝 a,(A.read (Z b)).2.1=(A.read (Z a)).2.1):
    ∀i j:I,OriginalTrueOrdinaryGeneratorChain H (Z i) (Z j):=by
  have near(a:I):∀ᶠ b in 𝓝 a,OriginalTrueOrdinaryGeneratorChain H (Z a) (Z b):=by
    obtain ⟨A,lab⟩:=same a
    obtain ⟨O,oo,oa,_,pair⟩:=A.two_sufficiently_nearby_real_horizon_events_with_equal_angular_readings_are_the_actual_endpoints_of_one_and_the_same_nonstationary_native_null_generator_segment
    filter_upwards [lab,(zc.tendsto a).eventually (oo.mem_nhds oa)] with b ab ob
    obtain ⟨lo,hi,along⟩:=pair (Z a) oa (Z b) ob (face a) (face b) ab.symm
    let c:=fun t:ℝ=>A.toPhysical (t,((A.read (Z a)).2.1,0))
    let l:=(A.read (Z a)).1
    let h:=(A.read (Z b)).1
    have traj:∀t∈uIcc l h,c t∈H.HplusClosed ∧ MDifferentiableAt RModel STModel c t ∧
        velocity c t≠0 ∧ H.g (c t) (velocity c t) (velocity c t)=0:=by
      intro t ht
      obtain ⟨_,mem,_,d,non,iso⟩:=along t ht
      exact ⟨mem,d,non,iso⟩
    have g:=OriginalTrueOrdinaryGeneratorChain.segment (H:=H) c l h traj
    change c l=Z a at lo
    change c h=Z b at hi
    rw [lo,hi] at g
    exact g
  intro i j
  let V:Set I:={k|OriginalTrueOrdinaryGeneratorChain H (Z i) (Z k)}
  have op:IsOpen V:=by
    rw [isOpen_iff_mem_nhds]
    intro a ea
    exact (near a).mono (fun _ ab=>OriginalTrueOrdinaryGeneratorChain.append ea ab)
  have cl:IsOpen Vᶜ:=by
    rw [isOpen_iff_mem_nhds]
    intro a ea
    exact (near a).mono (fun _ ab eb=>ea (OriginalTrueOrdinaryGeneratorChain.append eb ab.reverse))
  have all:V=Set.univ:=(show IsClopen V from ⟨isOpen_compl_iff.mp cl,op⟩).eq_univ ⟨i,OriginalTrueOrdinaryGeneratorChain.stay (Z i)⟩
  have ej:j∈V:=by rw [all];exact Set.mem_univ j
  exact ej
end
end EMClassification
#print axioms EMClassification.an_actual_continuous_horizon_path_with_locally_fixed_true_screen_labels_lies_on_one_finite_chain_of_genuine_physical_nonzero_null_segments
