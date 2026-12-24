import CAUSAL_ACTUAL_COVER_PROJECTED_REACH

open Set
namespace EMClassification

variable {M Y : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace Y]

/-- Strict pieces use the same actual continuous lift and exact
physical derivative condition, with the strict timelike inequality. -/
def ActualCoverProjectedTimelikePiece (g : MetricField M) (V : (x : M) → TVec x)
    (D : Set M) (p : Y → D) (a b : Y) : Prop :=
  ∃ (c : ℝ → M) (d : ℝ → Y),
    d 0 = a ∧ d 1 = b ∧
    ContinuousOn d (Icc (0 : ℝ) 1) ∧
    EqOn c (fun t => (p (d t)).val) (Icc (0 : ℝ) 1) ∧
    ContinuousOn c (Icc (0 : ℝ) 1) ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, MDifferentiableAt RModel STModel c t ∧
      FutureTimelike g V (c t) (velocity c t)

def ActualCoverProjectedChronological (g : MetricField M) (V : (x : M) → TVec x)
    (D : Set M) (p : Y → D) : Y → Y → Prop :=
  Relation.TransGen (ActualCoverProjectedTimelikePiece g V D p)

theorem actualCoverProjectedTimelikePiece_toCausal
    (g : MetricField M) (V : (x : M) → TVec x)
    (D : Set M) (p : Y → D) {a b : Y}
    (h : ActualCoverProjectedTimelikePiece g V D p a b) :
    ActualCoverProjectedPiece g V D p a b := by
  obtain ⟨c,d,h0,h1,hd,hread,hc,hv⟩ := h
  exact ⟨c,d,h0,h1,hd,hread,hc,fun t ht =>
    ⟨(hv t ht).1,(hv t ht).2.1.le,(hv t ht).2.2⟩⟩

theorem actualCoverProjectedChronological_toReach
    (g : MetricField M) (V : (x : M) → TVec x)
    (D : Set M) (p : Y → D) {a b : Y}
    (h : ActualCoverProjectedChronological g V D p a b) :
    ActualCoverProjectedReach g V D p a b := by
  change Relation.TransGen (ActualCoverProjectedTimelikePiece g V D p) a b at h
  induction h with
  | single hp => exact Relation.ReflTransGen.single (actualCoverProjectedTimelikePiece_toCausal g V D p hp)
  | tail _ hp ih => exact ih.tail (actualCoverProjectedTimelikePiece_toCausal g V D p hp)

theorem actualCoverProjectedChronological_forget
    (g : MetricField M) (V : (x : M) → TVec x)
    (D : Set M) (p : Y → D) {a b : Y}
    (h : ActualCoverProjectedChronological g V D p a b) :
    Chronological g V (p a).val (p b).val := by
  have hp {y z : Y} (h : ActualCoverProjectedTimelikePiece g V D p y z) :
      TimelikePiece g V (p y).val (p z).val := by
    obtain ⟨c,d,hd0,hd1,_,hcd,hc,hv⟩ := h
    have h0 := hcd (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
    have h1 := hcd (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
    exact ⟨c,h0.trans (congrArg (fun y => (p y).val) hd0),
      h1.trans (congrArg (fun y => (p y).val) hd1),hc,hv⟩
  change Relation.TransGen (ActualCoverProjectedTimelikePiece g V D p) a b at h
  induction h with
  | single h => exact Relation.TransGen.single (hp h)
  | tail _ h ih => exact ih.tail (hp h)

end EMClassification

#print axioms EMClassification.actualCoverProjectedTimelikePiece_toCausal
#print axioms EMClassification.actualCoverProjectedChronological_toReach
#print axioms EMClassification.actualCoverProjectedChronological_forget
