import CAUSAL_ACTUAL_FIRST_ARRIVAL_LABEL_COMPRESSION_R2

open Set
namespace EMClassification

/-- Realize the list-indexed relation by its genuine ordered joints. This
neither chooses new causal endpoints nor changes the covering sheet of
any of the original edges. -/
theorem ActualLabelledReach.jointRead
    {X I : Type*} {J : X → X → Prop} {V : I → Set X}
    {x y : X} {l : List I} (h : ActualLabelledReach J V x l y) :
    ∃ u : ℕ → X, u 0 = x ∧ u l.length = y ∧
      ∀ j (hj : j < l.length),
        u j ∈ V (l[j]'hj) ∧ u (j+1) ∈ V (l[j]'hj) ∧ J (u j) (u (j+1)) := by
  induction h with
  | nil x =>
    refine ⟨fun _ => x,rfl,rfl,?_⟩
    intro j hj
    exact (Nat.not_lt_zero j hj).elim
  | @cons i x y z l hx hy hxy htail ih =>
    obtain ⟨u,hu0,huz,hu⟩ := ih
    let v : ℕ → X
      | 0 => x
      | n+1 => u n
    refine ⟨v,rfl,?_,?_⟩
    · change u l.length = z
      exact huz
    · intro j hj
      cases j with
      | zero =>
        change x ∈ V i ∧ u 0 ∈ V i ∧ J x (u 0)
        rw [hu0]
        exact ⟨hx,hy,hxy⟩
      | succ j =>
        have hj' : j < l.length := Nat.lt_of_succ_lt_succ hj
        exact hu j hj'

end EMClassification

#print axioms EMClassification.ActualLabelledReach.jointRead
