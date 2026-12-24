import INPUT_FOUNDATION

open Set
namespace EMClassification

variable {M Y : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace Y]

/-- A cover piece recorded by its actual continuous lift and its written
projection. The physical derivative and cone conditions are precisely
those of the original exterior piece. To use this as the smooth-cover
causal relation one must prove its compatibility with the local smooth
pullback charts. -/
def ActualCoverProjectedPiece (g : MetricField M) (V : (x : M) → TVec x)
    (D : Set M) (p : Y → D) (a b : Y) : Prop :=
  ∃ (c : ℝ → M) (d : ℝ → Y),
    d 0 = a ∧ d 1 = b ∧
    ContinuousOn d (Icc (0 : ℝ) 1) ∧
    EqOn c (fun t => (p (d t)).val) (Icc (0 : ℝ) 1) ∧
    ContinuousOn c (Icc (0 : ℝ) 1) ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, MDifferentiableAt RModel STModel c t ∧
      FutureCausal g V (c t) (velocity c t)

def ActualCoverProjectedReach (g : MetricField M) (V : (x : M) → TVec x)
    (D : Set M) (p : Y → D) : Y → Y → Prop :=
  Relation.ReflTransGen (ActualCoverProjectedPiece g V D p)

theorem actualCoverProjectedPiece_forget
    (g : MetricField M) (V : (x : M) → TVec x)
    (D : Set M) (p : Y → D) {a b : Y}
    (h : ActualCoverProjectedPiece g V D p a b) :
    CausalPieceIn g V D (p a) (p b) := by
  obtain ⟨c,d,hda,hdb,_,hcd,hc,hv⟩ := h
  have h0 := hcd (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
  have h1 := hcd (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  refine ⟨c,h0.trans (congrArg (fun y => (p y).val) hda),
    h1.trans (congrArg (fun y => (p y).val) hdb),?_,hc,hv⟩
  intro t ht
  rw [hcd ht]
  exact (p (d t)).property

theorem actualCoverProjectedReach_forget
    (g : MetricField M) (V : (x : M) → TVec x)
    (D : Set M) (p : Y → D) {a b : Y}
    (h : ActualCoverProjectedReach g V D p a b) :
    CausalIn g V D (p a) (p b) := by
  change Relation.ReflTransGen (ActualCoverProjectedPiece g V D p) a b at h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (actualCoverProjectedPiece_forget g V D p hbc)

end EMClassification

#print axioms EMClassification.actualCoverProjectedPiece_forget
#print axioms EMClassification.actualCoverProjectedReach_forget
