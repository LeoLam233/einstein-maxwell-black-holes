import EINSTEIN_MAXWELL
import Mathlib.Tactic.FinCases

/-! The sign symbol below is exactly the one used by the physical Hodge
operator, including time-first orientation. This supplies the actual
finite-dimensional contraction signs for the Komar calculation. -/
namespace EMClassification.Tod4
open scoped BigOperators
noncomputable section

theorem leviCivita_at_perm (p : Equiv.Perm Ix4) :
    leviCivita (p 0) (p 1) (p 2) (p 3) = ((p.sign : ℤ) : ℝ) := by
  classical
  unfold leviCivita
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hqp
    have hn : ¬(q 0 = p 0 ∧ q 1 = p 1 ∧ q 2 = p 2 ∧ q 3 = p 3) := by
      rintro ⟨h0,h1,h2,h3⟩
      apply hqp
      apply Equiv.ext; intro i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    simp [hn]
  · simp

def leviSlots (s : Ix4 → Ix4) : ℝ := leviCivita (s 0) (s 1) (s 2) (s 3)

theorem leviSlots_zero_of_not_injective (u : Ix4 → Ix4) (hu : ¬ Function.Injective u) :
    leviSlots u = 0 := by
  classical
  unfold leviSlots leviCivita
  apply Finset.sum_eq_zero
  intro p _
  have hn : ¬(p 0 = u 0 ∧ p 1 = u 1 ∧ p 2 = u 2 ∧ p 3 = u 3) := by
    rintro ⟨h0,h1,h2,h3⟩
    have he : ⇑p = u := by
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    exact hu (he ▸ p.injective)
  simp [hn]

theorem leviSlots_reindex (u : Ix4 → Ix4) (q : Equiv.Perm Ix4) :
    leviSlots (fun i => u (q i)) = ((q.sign : ℤ) : ℝ) * leviSlots u := by
  classical
  by_cases he : Function.Injective u
  · have hs : Function.Surjective u := (Finite.injective_iff_surjective).mp he
    let p : Equiv.Perm Ix4 := Equiv.ofBijective u ⟨he,hs⟩
    have hp : ⇑p = u := rfl
    rw [← hp]
    change leviCivita ((p*q) 0) ((p*q) 1) ((p*q) 2) ((p*q) 3) = _
    rw [leviCivita_at_perm, show leviSlots (⇑p) = ((p.sign : ℤ) : ℝ) from leviCivita_at_perm p]
    calc
      ((Equiv.Perm.sign (p*q) : ℤ) : ℝ) =
          (((p.sign : ℤ) * (q.sign : ℤ) : ℤ) : ℝ) := by rw [map_mul]; rfl
      _ = _ := by rw [Int.cast_mul]; exact mul_comm _ _
  · have hc : ¬ Function.Injective (fun i => u (q i)) := by
      intro h
      apply he
      intro a b hab
      have eq : q.symm a = q.symm b := h (by simpa using hab)
      exact q.symm.injective eq
    rw [leviSlots_zero_of_not_injective _ he, leviSlots_zero_of_not_injective _ hc, mul_zero]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.leviCivita_at_perm
#print axioms EMClassification.Tod4.leviSlots_zero_of_not_injective
#print axioms EMClassification.Tod4.leviSlots_reindex
