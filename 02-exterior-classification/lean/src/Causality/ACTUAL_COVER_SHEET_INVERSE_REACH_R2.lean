import CAUSAL_ACTUAL_COVER_PROJECTED_REACH

open Set
namespace EMClassification

variable {M Y : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace Y]

/-- Lift one genuine confined causal piece by the continuous inverse of
the chosen sheet. Its written path and physical cone conditions are
unchanged. The total lift outside the closed parameter interval is
irrelevant; no differentiability of this arbitrary extension is used. -/
theorem actualCoverProjectedPiece_of_sheetInverse
    (g : MetricField M) (V : (x : M) → TVec x)
    (D U : Set M) (p : Y → D) (q : U → Y) (hq : Continuous q)
    (hinv : ∀ x : U, (p (q x)).val = x.val) {a b : U}
    (h : CausalPieceIn g V U a b) :
    ActualCoverProjectedPiece g V D p (q a) (q b) := by
  classical
  obtain ⟨c,h0,h1,hm,hc,hv⟩ := h
  let I := Icc (0 : ℝ) 1
  let j : I → U := fun t => ⟨c t.val,hm t.property⟩
  let d (t : ℝ) := if ht : t ∈ I then q (j ⟨t,ht⟩) else q a
  have hj : Continuous j :=
    (continuousOn_iff_continuous_domRestrict.mp hc).subtype_mk (fun t => hm t.property)
  have hdread (t : I) : d t.val = q (j t) := by
    simp only [d,dite_eq_left,t.property]
  have hd : ContinuousOn d I := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have he : I.domRestrict d = q ∘ j := funext hdread
    rw [he]
    exact hq.comp hj
  have ht0 : (0 : ℝ) ∈ I := ⟨le_rfl,zero_le_one⟩
  have ht1 : (1 : ℝ) ∈ I := ⟨zero_le_one,le_rfl⟩
  have ha : j ⟨0,ht0⟩ = a := Subtype.ext h0
  have hb : j ⟨1,ht1⟩ = b := Subtype.ext h1
  refine ⟨c,d,(hdread ⟨0,ht0⟩).trans (congrArg q ha),
    (hdread ⟨1,ht1⟩).trans (congrArg q hb),hd,?_,hc,hv⟩
  intro t ht
  exact (hinv (j ⟨t,ht⟩)).symm.trans
    (congrArg (fun y => (p y).val) (hdread ⟨t,ht⟩).symm)

theorem actualCoverProjectedReach_of_sheetInverse
    (g : MetricField M) (V : (x : M) → TVec x)
    (D U : Set M) (p : Y → D) (q : U → Y) (hq : Continuous q)
    (hinv : ∀ x : U, (p (q x)).val = x.val) {a b : U}
    (h : CausalIn g V U a b) :
    ActualCoverProjectedReach g V D p (q a) (q b) := by
  change Relation.ReflTransGen (CausalPieceIn g V U) a b at h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    exact ih.tail (actualCoverProjectedPiece_of_sheetInverse g V D U p q hq hinv hbc)

end EMClassification

#print axioms EMClassification.actualCoverProjectedPiece_of_sheetInverse
#print axioms EMClassification.actualCoverProjectedReach_of_sheetInverse
