import DOC_ACTUAL_PROJECTED_CONNECTOR_DIAMOND
import DOC_CAUSAL_RESTRICTION_R2
import CAUSAL_POSITIVE_AFFINE_PIECE_R3

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Manifold Topology ContDiff
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Re-use the actual ambient timelike pieces; record where
their whole continuous curves run, with all original velocities. -/
def actualGraphTrueTimelikePieceOn (g : MetricField M) (V : (x : M)→TVec x) (L : Set M)
    (p q : M) : Prop :=
  ∃ c : ℝ→M,c 0=p∧c 1=q∧MapsTo c (Icc (0:ℝ) 1) L∧ContinuousOn c (Icc (0:ℝ) 1)∧
    ∀ t∈Ioo (0:ℝ) 1,MDifferentiableAt RModel STModel c t∧FutureTimelike g V (c t) (velocity c t)

def actualGraphTrueTimelikeConnectsOn (g : MetricField M) (V : (x : M)→TVec x) (L : Set M)
    (p q : M) : Prop :=
  Relation.TransGen (actualGraphTrueTimelikePieceOn g V L) p q

omit [IsManifold STModel ∞ M] in
theorem actualGraph_same_true_paths_are_timelike_for_any_other_metric_preserving_the_future_cone_on_their_actual_carrier
    (g g' : MetricField M) (V V' : (x : M)→TVec x) (L : Set M)
    (keep : ∀ x∈L,∀ u : TVec x,FutureTimelike g V x u→FutureTimelike g' V' x u)
    {p q : M} (h : actualGraphTrueTimelikeConnectsOn g V L p q) :
    actualGraphTrueTimelikeConnectsOn g' V' L p q := by
  have P {a b : M} (H : actualGraphTrueTimelikePieceOn g V L a b) :
      actualGraphTrueTimelikePieceOn g' V' L a b := by
    obtain ⟨c,ca,cb,C,cc,cv⟩ := H
    exact ⟨c,ca,cb,C,cc,fun t T=>⟨(cv t T).1,keep _ (C (Ioo_subset_Icc_self T)) _ (cv t T).2⟩⟩
  induction h with
  | single H => exact Relation.TransGen.single (P H)
  | tail _ H ih => exact ih.tail (P H)

set_option maxHeartbeats 6600000 in
/-- An actual chronological chain between causally bracketed
original endpoints uses the same timelike pieces inside
the original compact diamond, not a larger unrelated tube.
An intermediate physical point on any piece is located by
restricting its same curve parameters in both directions. -/
theorem actualGraph_each_true_original_timelike_chain_stays_in_the_compact_diamond_of_its_causal_brackets
    (H : ClassificationInput (M:=M) (S:=S)) (l r : H.outside) :
    let L : Set H.outside := {z | CausalIn H.g H.timeDirection H.outside l z∧
      CausalIn H.g H.timeDirection H.outside z r}
    ∀ {p q : M},Chronological H.g H.timeDirection p q →
      ∀ (P : p∈H.outside) (Q : q∈H.outside),
        CausalIn H.g H.timeDirection H.outside l ⟨p,P⟩ →
        CausalIn H.g H.timeDirection H.outside ⟨q,Q⟩ r →
        actualGraphTrueTimelikeConnectsOn H.g H.timeDirection ((Subtype.val : H.outside→M) '' L) p q := by
  intro L p q c
  let E := H.saturatedEnd
  have onto {a b : M} (B : Chronological H.g H.timeDirection a b)
      (aD : a∈H.outside) (bD : b∈H.outside) :
      CausalIn H.g H.timeDirection H.outside ⟨a,aD⟩ ⟨b,bD⟩ :=
    chronological_to_relative_actual H.g H.timeDirection E B aD bD
  induction c with
  | @single q edge =>
    intro P Q pre post
    apply Relation.TransGen.single
    obtain ⟨γ,a,b,cc,cv⟩ := edge
    refine ⟨γ,a,b,?_,cc,cv⟩
    intro t T
    have pq : Chronological H.g H.timeDirection p q := .single ⟨γ,a,b,cc,cv⟩
    by_cases t0 : t=0
    · subst t
      rw [a]
      exact ⟨⟨p,P⟩,⟨pre,(onto pq P Q).trans post⟩,rfl⟩
    by_cases t1 : t=1
    · subst t
      rw [b]
      exact ⟨⟨q,Q⟩,⟨pre.trans (onto pq P Q),post⟩,rfl⟩
    have tl : 0<t := lt_of_le_of_ne T.1 (Ne.symm t0)
    have tr : t<1 := lt_of_le_of_ne T.2 t1
    have before := timelikePiece_positiveAffineCut H.g H.timeDirection γ (a:=0) (b:=t) le_rfl tl T.2 cc cv
    have after := timelikePiece_positiveAffineCut H.g H.timeDirection γ (a:=t) (b:=1) T.1 tr le_rfl cc cv
    rw [a] at before
    rw [b] at after
    have pz : Chronological H.g H.timeDirection p (γ t) := .single before
    have zq : Chronological H.g H.timeDirection (γ t) q := .single after
    have zD : γ t∈H.outside := chronoPastFuture_mem_of_between H.g H.timeDirection E P Q pz zq
    exact ⟨⟨γ t,zD⟩,⟨pre.trans (onto pz P zD),(onto zq zD Q).trans post⟩,rfl⟩
  | @tail m q front last ih =>
    intro P Q pre post
    have mq : Chronological H.g H.timeDirection m q := .single last
    have Mq : m∈H.outside := chronoPastFuture_mem_of_between H.g H.timeDirection E P Q front mq
    have fromMid := (onto mq Mq Q).trans post
    have cn := ih P Mq pre fromMid
    have before := pre.trans (onto front P Mq)
    obtain ⟨γ,a,b,cc,cv⟩ := last
    have member : MapsTo γ (Icc (0:ℝ) 1) ((Subtype.val : H.outside→M) '' L) := by
      intro t T
      by_cases t0 : t=0
      · subst t
        rw [a]
        exact ⟨⟨m,Mq⟩,⟨before,fromMid⟩,rfl⟩
      by_cases t1 : t=1
      · subst t
        rw [b]
        exact ⟨⟨q,Q⟩,⟨before.trans (onto mq Mq Q),post⟩,rfl⟩
      have tl : 0<t := lt_of_le_of_ne T.1 (Ne.symm t0)
      have tr : t<1 := lt_of_le_of_ne T.2 t1
      have A := timelikePiece_positiveAffineCut H.g H.timeDirection γ (a:=0) (b:=t) le_rfl tl T.2 cc cv
      have B := timelikePiece_positiveAffineCut H.g H.timeDirection γ (a:=t) (b:=1) T.1 tr le_rfl cc cv
      rw [a] at A
      rw [b] at B
      have mz : Chronological H.g H.timeDirection m (γ t) := .single A
      have zq : Chronological H.g H.timeDirection (γ t) q := .single B
      have zD : γ t∈H.outside := chronoPastFuture_mem_of_between H.g H.timeDirection E Mq Q mz zq
      exact ⟨⟨γ t,zD⟩,⟨before.trans (onto mz Mq zD),(onto zq zD Q).trans post⟩,rfl⟩
    exact cn.tail ⟨γ,a,b,member,cc,cv⟩

set_option maxHeartbeats 5600000 in
/-- The original raw exterior and one compact core supply
literal time endpoints of the same future timelike far
orbit, and a single compact closed causal diamond containing
true timelike curves in both directions. Any later metric
family that preserves the original future timelike cone
on this one compact carrier can re-use those very paths. -/
theorem _root_.EMClassification.ClassificationInput.actualGraph_the_original_compact_core_and_one_true_outer_line_pay_a_fixed_compact_timelike_path_window
    (H : ClassificationInput (M:=M) (S:=S)) (z : SpaceModel) (hz : H.R<‖z‖)
    (K : Set H.outside) (KC : IsCompact K) :
    let ℓ := fun t=>H.flow.eval t (H.selectedEnd.ι z)
    ∃ (a b : ℝ) (L : Set M),IsCompact L∧L⊆H.outside∧
      ∀ x∈K,actualGraphTrueTimelikeConnectsOn H.g H.timeDirection L (ℓ a) x.val∧
        actualGraphTrueTimelikeConnectsOn H.g H.timeDirection L x.val (ℓ b) := by
  intro ℓ
  obtain ⟨a,b,B⟩ := H.actualFixedEndCompactBracket z hz K KC
  let G : H.FarLabel := ⟨z,hz⟩
  let m : H.outside := (H.actualTailCut G).val
  let l := stationaryRestriction H.flow H.outside H.outside_stationary a m
  let r := stationaryRestriction H.flow H.outside H.outside_stationary b m
  have mo : m.val=H.selectedEnd.ι z := H.actualTailCut_val G
  have lo : l.val=ℓ a := by
    change H.flow.eval a m.val=_
    rw [mo]
  have ro : r.val=ℓ b := by
    change H.flow.eval b m.val=_
    rw [mo]
  let L : Set H.outside := {x | CausalIn H.g H.timeDirection H.outside l x∧CausalIn H.g H.timeDirection H.outside x r}
  refine ⟨a,b,(Subtype.val : H.outside→M) '' L,
    (H.globally_hyperbolic.2 l r).image continuous_subtype_val,?_ ,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  · intro x X
    have before : Chronological H.g H.timeDirection l.val x.val := lo.symm ▸ (B x X).1
    have after : Chronological H.g H.timeDirection x.val r.val := ro.symm ▸ (B x X).2
    have b' := chronological_to_relative_actual H.g H.timeDirection H.saturatedEnd before l.property x.property
    have a' := chronological_to_relative_actual H.g H.timeDirection H.saturatedEnd after x.property r.property
    refine ⟨?_,?_⟩
    · rw [←lo]
      exact actualGraph_each_true_original_timelike_chain_stays_in_the_compact_diamond_of_its_causal_brackets
        H l r before l.property x.property (.refl) a'
    · rw [←ro]
      exact actualGraph_each_true_original_timelike_chain_stays_in_the_compact_diamond_of_its_causal_brackets
        H l r after x.property r.property b' (.refl)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_same_true_paths_are_timelike_for_any_other_metric_preserving_the_future_cone_on_their_actual_carrier
#print axioms EMClassification.Tod4.actualGraph_each_true_original_timelike_chain_stays_in_the_compact_diamond_of_its_causal_brackets
#print axioms EMClassification.ClassificationInput.actualGraph_the_original_compact_core_and_one_true_outer_line_pay_a_fixed_compact_timelike_path_window
