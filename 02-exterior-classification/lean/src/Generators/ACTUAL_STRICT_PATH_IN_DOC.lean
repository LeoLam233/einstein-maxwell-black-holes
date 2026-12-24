import TOD6_HORIZON_GENERATOR_ACTUAL_FIXED_LINE_BARRIER_COMMUNICATION
import CAUSAL_ACTUAL_TIMELIKE_STATION_CONFINEMENT_R2

open Set
open scoped Manifold
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- A written strict original timelike piece whose image is inside
    the original exterior (its strict velocity is retained). -/
def ClassificationInput.HorizonStrictPieceIn (H : ClassificationInput (M:=M) (S:=S))
    (p q : H.outside) : Prop :=
  ∃ c : ℝ → M, c 0 = p.val ∧ c 1 = q.val ∧ ContinuousOn c (Icc (0:ℝ) 1) ∧
    MapsTo c (Icc (0:ℝ) 1) H.outside ∧
    ∀ t ∈ Ioo (0:ℝ) 1, MDifferentiableAt RModel STModel c t ∧
      FutureTimelike H.g H.timeDirection (c t) (velocity c t)

theorem ClassificationInput.horizon_strict_piece_stays_in_original_DOC
    (H : ClassificationInput (M:=M) (S:=S))
    (p q : H.outside) (h : TimelikePiece H.g H.timeDirection p.val q.val) :
    H.HorizonStrictPieceIn p q := by
  obtain ⟨c,h₀,h₁,hC,hV⟩ := h
  refine ⟨c,h₀,h₁,hC,?_,hV⟩
  intro t ht
  rcases ht.1.eq_or_lt with heq|ht0
  · rw [←heq,h₀]
    exact p.property
  rcases ht.2.eq_or_lt with heq|ht1
  · rw [heq,h₁]
    exact q.property
  have hl := timelikePiece_positiveAffineCut H.g H.timeDirection c (a:=0) (b:=t)
    le_rfl ht0 ht.2 hC hV
  have hr := timelikePiece_positiveAffineCut H.g H.timeDirection c (a:=t) (b:=1)
    ht.1 ht1 le_rfl hC hV
  rw [h₀] at hl
  rw [h₁] at hr
  exact chronoPastFuture_mem_of_between H.g H.timeDirection H.saturatedEnd
    p.property q.property (Relation.TransGen.single hl) (Relation.TransGen.single hr)

/-- The communication path can be taken with every original segment
    strictly timelike and in the very same DOC, not just causal. -/
theorem ClassificationInput.horizon_original_chronological_strict_chain
    (H : ClassificationInput (M:=M) (S:=S))
    {p q : M} (hp : p ∈ H.outside) (hq : q ∈ H.outside)
    (h : Chronological H.g H.timeDirection p q) :
    Relation.TransGen H.HorizonStrictPieceIn ⟨p,hp⟩ ⟨q,hq⟩ := by
  change Relation.TransGen (TimelikePiece H.g H.timeDirection) p q at h
  induction h with
  | single h =>
    exact Relation.TransGen.single (H.horizon_strict_piece_stays_in_original_DOC _ _ h)
  | @tail m q hpm hmq ih =>
    have hm := chronoPastFuture_mem_of_between H.g H.timeDirection H.saturatedEnd
      hp hq hpm (Relation.TransGen.single hmq)
    exact Relation.TransGen.tail (ih hm) (H.horizon_strict_piece_stays_in_original_DOC _ _ hmq)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.horizon_strict_piece_stays_in_original_DOC
#print axioms EMClassification.ClassificationInput.horizon_original_chronological_strict_chain