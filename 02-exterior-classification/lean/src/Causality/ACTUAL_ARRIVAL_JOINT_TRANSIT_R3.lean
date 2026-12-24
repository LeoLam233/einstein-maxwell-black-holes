import Mathlib.Logic.Relation
import Mathlib.Data.Nat.Basic

namespace EMClassification

/-- Every numbered joint remains between the two original endpoints
after compressing a finite word. The relation in this result is the
actual lifted reach in the application; its projection may then be
bounded by one genuine compact diamond. -/
theorem actualArrival_jointTransit
    {X : Type*} {J : X → X → Prop}
    (hrefl : ∀ x, J x x)
    (htrans : ∀ ⦃ a b c : X ⦄, J a b → J b c → J a c)
    (u : Nat → X) (N : Nat)
    (h : ∀ j < N, J (u j) (u (j+1))) :
    ∀ j ≤ N, J (u 0) (u j) ∧ J (u j) (u N) := by
  have hfor : ∀ j ≤ N, J (u 0) (u j) := by
    intro j
    induction j with
    | zero => intro _; exact hrefl _
    | succ j ih =>
      intro hj
      have hlt := Nat.lt_of_succ_le hj
      exact htrans (ih (Nat.le_trans (Nat.le_succ j) hlt)) (h j hlt)
  have hback (n : Nat) (hn : n ≤ N) :
      ∀ j ≤ n, J (u j) (u n) := by
    induction n with
    | zero =>
      intro j hj
      have he : j = 0 := Nat.eq_zero_of_le_zero hj
      subst j
      exact hrefl _
    | succ n ih =>
      intro j hj
      by_cases he : j = n+1
      · subst j
        exact hrefl _
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (lt_of_le_of_ne hj he)
      have hlt := Nat.lt_of_succ_le hn
      exact htrans (ih (Nat.le_trans (Nat.le_succ n) hlt) j hjn) (h n hlt)
  exact fun j hj => ⟨hfor j hj,hback N (Nat.le_refl N) j hj⟩

end EMClassification

#print axioms EMClassification.actualArrival_jointTransit
