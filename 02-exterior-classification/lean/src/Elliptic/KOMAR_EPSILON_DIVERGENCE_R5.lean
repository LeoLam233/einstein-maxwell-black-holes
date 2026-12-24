import TOD4_LEVICIVITA_KOMAR_R5
import Mathlib.Tactic.NormNum

/-! The four-dimensional signed contraction used in d* for the original
coordinate Hodge definition, with no axiomatic finite table. -/
namespace EMClassification.Tod4
open scoped BigOperators
noncomputable section

private theorem eps_eq01 (a c d : Ix4) : leviCivita a a c d = 0 := by
  let u : Ix4 → Ix4 := ![a,a,c,d]
  exact leviSlots_zero_of_not_injective u (fun h => (by decide : (0 : Ix4) ≠ 1)
    (h (a₁ := 0) (a₂ := 1) rfl))

private theorem eps_eq02 (a b d : Ix4) : leviCivita a b a d = 0 := by
  let u : Ix4 → Ix4 := ![a,b,a,d]
  exact leviSlots_zero_of_not_injective u (fun h => (by decide : (0 : Ix4) ≠ 2)
    (h (a₁ := 0) (a₂ := 2) rfl))

private theorem eps_eq03 (a b c : Ix4) : leviCivita a b c a = 0 := by
  let u : Ix4 → Ix4 := ![a,b,c,a]
  exact leviSlots_zero_of_not_injective u (fun h => (by decide : (0 : Ix4) ≠ 3)
    (h (a₁ := 0) (a₂ := 3) rfl))

private theorem eps_eq12 (a b d : Ix4) : leviCivita a b b d = 0 := by
  let u : Ix4 → Ix4 := ![a,b,b,d]
  exact leviSlots_zero_of_not_injective u (fun h => (by decide : (1 : Ix4) ≠ 2)
    (h (a₁ := 1) (a₂ := 2) rfl))

private theorem eps_eq13 (a b c : Ix4) : leviCivita a b c b = 0 := by
  let u : Ix4 → Ix4 := ![a,b,c,b]
  exact leviSlots_zero_of_not_injective u (fun h => (by decide : (1 : Ix4) ≠ 3)
    (h (a₁ := 1) (a₂ := 3) rfl))

private theorem eps_eq23 (a b c : Ix4) : leviCivita a b c c = 0 := by
  let u : Ix4 → Ix4 := ![a,b,c,c]
  exact leviSlots_zero_of_not_injective u (fun h => (by decide : (2 : Ix4) ≠ 3)
    (h (a₁ := 2) (a₂ := 3) rfl))

private theorem eps0123 : leviCivita 0 1 2 3 = 1 := by
  let p : Equiv.Perm Ix4 := (1 : Equiv.Perm Ix4)
  have h0 : p 0 = 0 := by decide
  have h1 : p 1 = 1 := by decide
  have h2 : p 2 = 2 := by decide
  have h3 : p 3 = 3 := by decide
  have h := leviCivita_at_perm p
  rw [h0,h1,h2,h3] at h
  rw [h]
  norm_num [p, Equiv.Perm.sign_swap]

private theorem eps0132 : leviCivita 0 1 3 2 = -1 := by
  let p : Equiv.Perm Ix4 := ((1 : Equiv.Perm Ix4) * Equiv.swap (2 : Ix4) 3)
  have h0 : p 0 = 0 := by decide
  have h1 : p 1 = 1 := by decide
  have h2 : p 2 = 3 := by decide
  have h3 : p 3 = 2 := by decide
  have h := leviCivita_at_perm p
  rw [h0,h1,h2,h3] at h
  rw [h]
  norm_num [p, Equiv.Perm.sign_swap]

private theorem eps0213 : leviCivita 0 2 1 3 = -1 := by
  let p : Equiv.Perm Ix4 := ((1 : Equiv.Perm Ix4) * Equiv.swap (1 : Ix4) 2)
  have h0 : p 0 = 0 := by decide
  have h1 : p 1 = 2 := by decide
  have h2 : p 2 = 1 := by decide
  have h3 : p 3 = 3 := by decide
  have h := leviCivita_at_perm p
  rw [h0,h1,h2,h3] at h
  rw [h]
  norm_num [p, Equiv.Perm.sign_swap]

private theorem eps0231 : leviCivita 0 2 3 1 = 1 := by
  let p : Equiv.Perm Ix4 := (((1 : Equiv.Perm Ix4) * Equiv.swap (1 : Ix4) 2) * Equiv.swap (2 : Ix4) 3)
  have h0 : p 0 = 0 := by decide
  have h1 : p 1 = 2 := by decide
  have h2 : p 2 = 3 := by decide
  have h3 : p 3 = 1 := by decide
  have h := leviCivita_at_perm p
  rw [h0,h1,h2,h3] at h
  rw [h]
  norm_num [p, Equiv.Perm.sign_swap]

private theorem eps0312 : leviCivita 0 3 1 2 = 1 := by
  let p : Equiv.Perm Ix4 := (((1 : Equiv.Perm Ix4) * Equiv.swap (1 : Ix4) 3) * Equiv.swap (2 : Ix4) 3)
  have h0 : p 0 = 0 := by decide
  have h1 : p 1 = 3 := by decide
  have h2 : p 2 = 1 := by decide
  have h3 : p 3 = 2 := by decide
  have h := leviCivita_at_perm p
  rw [h0,h1,h2,h3] at h
  rw [h]
  norm_num [p, Equiv.Perm.sign_swap]

private theorem eps0321 : leviCivita 0 3 2 1 = -1 := by
  let p : Equiv.Perm Ix4 := ((1 : Equiv.Perm Ix4) * Equiv.swap (1 : Ix4) 3)
  have h0 : p 0 = 0 := by decide
  have h1 : p 1 = 3 := by decide
  have h2 : p 2 = 2 := by decide
  have h3 : p 3 = 1 := by decide
  have h := leviCivita_at_perm p
  rw [h0,h1,h2,h3] at h
  rw [h]
  norm_num [p, Equiv.Perm.sign_swap]

private theorem eps1023 : leviCivita 1 0 2 3 = -1 := by
  let p : Equiv.Perm Ix4 := ((1 : Equiv.Perm Ix4) * Equiv.swap (0 : Ix4) 1)
  have h0 : p 0 = 1 := by decide
  have h1 : p 1 = 0 := by decide
  have h2 : p 2 = 2 := by decide
  have h3 : p 3 = 3 := by decide
  have h := leviCivita_at_perm p
  rw [h0,h1,h2,h3] at h
  rw [h]
  norm_num [p, Equiv.Perm.sign_swap]

private theorem eps1032 : leviCivita 1 0 3 2 = 1 := by
  let p : Equiv.Perm Ix4 := (((1 : Equiv.Perm Ix4) * Equiv.swap (0 : Ix4) 1) * Equiv.swap (2 : Ix4) 3)
  have h0 : p 0 = 1 := by decide
  have h1 : p 1 = 0 := by decide
  have h2 : p 2 = 3 := by decide
  have h3 : p 3 = 2 := by decide
  have h := leviCivita_at_perm p
  rw [h0,h1,h2,h3] at h
  rw [h]
  norm_num [p, Equiv.Perm.sign_swap]

private theorem eps1203 : leviCivita 1 2 0 3 = 1 := by
  let p : Equiv.Perm Ix4 := (((1 : Equiv.Perm Ix4) * Equiv.swap (0 : Ix4) 1) * Equiv.swap (1 : Ix4) 2)
  have h0 : p 0 = 1 := by decide
  have h1 : p 1 = 2 := by decide
  have h2 : p 2 = 0 := by decide
  have h3 : p 3 = 3 := by decide
  have h := leviCivita_at_perm p
  rw [h0,h1,h2,h3] at h
  rw [h]
  norm_num [p, Equiv.Perm.sign_swap]

private theorem eps1230 : leviCivita 1 2 3 0 = -1 := by
  let p : Equiv.Perm Ix4 := ((((1 : Equiv.Perm Ix4) * Equiv.swap (0 : Ix4) 1) * Equiv.swap (1 : Ix4) 2) * Equiv.swap (2 : Ix4) 3)
  have h0 : p 0 = 1 := by decide
  have h1 : p 1 = 2 := by decide
  have h2 : p 2 = 3 := by decide
  have h3 : p 3 = 0 := by decide
  have h := leviCivita_at_perm p
  rw [h0,h1,h2,h3] at h
  rw [h]
  norm_num [p, Equiv.Perm.sign_swap]

private theorem eps1302 : leviCivita 1 3 0 2 = -1 := by
  let p : Equiv.Perm Ix4 := ((((1 : Equiv.Perm Ix4) * Equiv.swap (0 : Ix4) 1) * Equiv.swap (1 : Ix4) 3) * Equiv.swap (2 : Ix4) 3)
  have h0 : p 0 = 1 := by decide
  have h1 : p 1 = 3 := by decide
  have h2 : p 2 = 0 := by decide
  have h3 : p 3 = 2 := by decide
  have h := leviCivita_at_perm p
  rw [h0,h1,h2,h3] at h
  rw [h]
  norm_num [p, Equiv.Perm.sign_swap]

private theorem eps1320 : leviCivita 1 3 2 0 = 1 := by
  let p : Equiv.Perm Ix4 := (((1 : Equiv.Perm Ix4) * Equiv.swap (0 : Ix4) 1) * Equiv.swap (1 : Ix4) 3)
  have h0 : p 0 = 1 := by decide
  have h1 : p 1 = 3 := by decide
  have h2 : p 2 = 2 := by decide
  have h3 : p 3 = 0 := by decide
  have h := leviCivita_at_perm p
  rw [h0,h1,h2,h3] at h
  rw [h]
  norm_num [p, Equiv.Perm.sign_swap]

private theorem eps2013 : leviCivita 2 0 1 3 = 1 := by
  let p : Equiv.Perm Ix4 := (((1 : Equiv.Perm Ix4) * Equiv.swap (0 : Ix4) 2) * Equiv.swap (1 : Ix4) 2)
  have h0 : p 0 = 2 := by decide
  have h1 : p 1 = 0 := by decide
  have h2 : p 2 = 1 := by decide
  have h3 : p 3 = 3 := by decide
  have h := leviCivita_at_perm p
  rw [h0,h1,h2,h3] at h
  rw [h]
  norm_num [p, Equiv.Perm.sign_swap]

private theorem eps2031 : leviCivita 2 0 3 1 = -1 := by
  let p : Equiv.Perm Ix4 := ((((1 : Equiv.Perm Ix4) * Equiv.swap (0 : Ix4) 2) * Equiv.swap (1 : Ix4) 2) * Equiv.swap (2 : Ix4) 3)
  have h0 : p 0 = 2 := by decide
  have h1 : p 1 = 0 := by decide
  have h2 : p 2 = 3 := by decide
  have h3 : p 3 = 1 := by decide
  have h := leviCivita_at_perm p
  rw [h0,h1,h2,h3] at h
  rw [h]
  norm_num [p, Equiv.Perm.sign_swap]

private theorem eps2103 : leviCivita 2 1 0 3 = -1 := by
  let p : Equiv.Perm Ix4 := ((1 : Equiv.Perm Ix4) * Equiv.swap (0 : Ix4) 2)
  have h0 : p 0 = 2 := by decide
  have h1 : p 1 = 1 := by decide
  have h2 : p 2 = 0 := by decide
  have h3 : p 3 = 3 := by decide
  have h := leviCivita_at_perm p
  rw [h0,h1,h2,h3] at h
  rw [h]
  norm_num [p, Equiv.Perm.sign_swap]

private theorem eps2130 : leviCivita 2 1 3 0 = 1 := by
  let p : Equiv.Perm Ix4 := (((1 : Equiv.Perm Ix4) * Equiv.swap (0 : Ix4) 2) * Equiv.swap (2 : Ix4) 3)
  have h0 : p 0 = 2 := by decide
  have h1 : p 1 = 1 := by decide
  have h2 : p 2 = 3 := by decide
  have h3 : p 3 = 0 := by decide
  have h := leviCivita_at_perm p
  rw [h0,h1,h2,h3] at h
  rw [h]
  norm_num [p, Equiv.Perm.sign_swap]

private theorem eps2301 : leviCivita 2 3 0 1 = 1 := by
  let p : Equiv.Perm Ix4 := (((1 : Equiv.Perm Ix4) * Equiv.swap (0 : Ix4) 2) * Equiv.swap (1 : Ix4) 3)
  have h0 : p 0 = 2 := by decide
  have h1 : p 1 = 3 := by decide
  have h2 : p 2 = 0 := by decide
  have h3 : p 3 = 1 := by decide
  have h := leviCivita_at_perm p
  rw [h0,h1,h2,h3] at h
  rw [h]
  norm_num [p, Equiv.Perm.sign_swap]

private theorem eps2310 : leviCivita 2 3 1 0 = -1 := by
  let p : Equiv.Perm Ix4 := ((((1 : Equiv.Perm Ix4) * Equiv.swap (0 : Ix4) 2) * Equiv.swap (1 : Ix4) 3) * Equiv.swap (2 : Ix4) 3)
  have h0 : p 0 = 2 := by decide
  have h1 : p 1 = 3 := by decide
  have h2 : p 2 = 1 := by decide
  have h3 : p 3 = 0 := by decide
  have h := leviCivita_at_perm p
  rw [h0,h1,h2,h3] at h
  rw [h]
  norm_num [p, Equiv.Perm.sign_swap]

private theorem eps3012 : leviCivita 3 0 1 2 = -1 := by
  let p : Equiv.Perm Ix4 := ((((1 : Equiv.Perm Ix4) * Equiv.swap (0 : Ix4) 3) * Equiv.swap (1 : Ix4) 3) * Equiv.swap (2 : Ix4) 3)
  have h0 : p 0 = 3 := by decide
  have h1 : p 1 = 0 := by decide
  have h2 : p 2 = 1 := by decide
  have h3 : p 3 = 2 := by decide
  have h := leviCivita_at_perm p
  rw [h0,h1,h2,h3] at h
  rw [h]
  norm_num [p, Equiv.Perm.sign_swap]

private theorem eps3021 : leviCivita 3 0 2 1 = 1 := by
  let p : Equiv.Perm Ix4 := (((1 : Equiv.Perm Ix4) * Equiv.swap (0 : Ix4) 3) * Equiv.swap (1 : Ix4) 3)
  have h0 : p 0 = 3 := by decide
  have h1 : p 1 = 0 := by decide
  have h2 : p 2 = 2 := by decide
  have h3 : p 3 = 1 := by decide
  have h := leviCivita_at_perm p
  rw [h0,h1,h2,h3] at h
  rw [h]
  norm_num [p, Equiv.Perm.sign_swap]

private theorem eps3102 : leviCivita 3 1 0 2 = 1 := by
  let p : Equiv.Perm Ix4 := (((1 : Equiv.Perm Ix4) * Equiv.swap (0 : Ix4) 3) * Equiv.swap (2 : Ix4) 3)
  have h0 : p 0 = 3 := by decide
  have h1 : p 1 = 1 := by decide
  have h2 : p 2 = 0 := by decide
  have h3 : p 3 = 2 := by decide
  have h := leviCivita_at_perm p
  rw [h0,h1,h2,h3] at h
  rw [h]
  norm_num [p, Equiv.Perm.sign_swap]

private theorem eps3120 : leviCivita 3 1 2 0 = -1 := by
  let p : Equiv.Perm Ix4 := ((1 : Equiv.Perm Ix4) * Equiv.swap (0 : Ix4) 3)
  have h0 : p 0 = 3 := by decide
  have h1 : p 1 = 1 := by decide
  have h2 : p 2 = 2 := by decide
  have h3 : p 3 = 0 := by decide
  have h := leviCivita_at_perm p
  rw [h0,h1,h2,h3] at h
  rw [h]
  norm_num [p, Equiv.Perm.sign_swap]

private theorem eps3201 : leviCivita 3 2 0 1 = -1 := by
  let p : Equiv.Perm Ix4 := ((((1 : Equiv.Perm Ix4) * Equiv.swap (0 : Ix4) 3) * Equiv.swap (1 : Ix4) 2) * Equiv.swap (2 : Ix4) 3)
  have h0 : p 0 = 3 := by decide
  have h1 : p 1 = 2 := by decide
  have h2 : p 2 = 0 := by decide
  have h3 : p 3 = 1 := by decide
  have h := leviCivita_at_perm p
  rw [h0,h1,h2,h3] at h
  rw [h]
  norm_num [p, Equiv.Perm.sign_swap]

private theorem eps3210 : leviCivita 3 2 1 0 = 1 := by
  let p : Equiv.Perm Ix4 := (((1 : Equiv.Perm Ix4) * Equiv.swap (0 : Ix4) 3) * Equiv.swap (1 : Ix4) 2)
  have h0 : p 0 = 3 := by decide
  have h1 : p 1 = 2 := by decide
  have h2 : p 2 = 1 := by decide
  have h3 : p 3 = 0 := by decide
  have h := leviCivita_at_perm p
  rw [h0,h1,h2,h3] at h
  rw [h]
  norm_num [p, Equiv.Perm.sign_swap]


set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unnecessarySeqFocus false in
theorem komar_epsilon_divergence
    (D : Ix4 → Ix4 → Ix4 → ℝ) (hD : ∀ a b c, D a b c = -D a c b)
    (i j k : Ix4) :
    (1/2) * ((∑ a : Ix4, ∑ b : Ix4, leviCivita j k a b * D i a b) +
        (∑ a : Ix4, ∑ b : Ix4, leviCivita k i a b * D j a b) +
        (∑ a : Ix4, ∑ b : Ix4, leviCivita i j a b * D k a b)) =
      -(∑ c : Ix4, leviCivita c i j k * (∑ a : Ix4, D a a c)) := by
  have hdiag (a b : Ix4) : D a b b = 0 := by linarith only [hD a b b]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [Fin.sum_univ_succ, eps0123, eps0132, eps0213, eps0231, eps0312, eps0321, eps1023, eps1032,
      eps1203, eps1230, eps1302, eps1320, eps2013, eps2031, eps2103, eps2130,
      eps2301, eps2310, eps3012, eps3021, eps3102, eps3120, eps3201, eps3210, eps_eq01, eps_eq02, eps_eq03, eps_eq12, eps_eq13, eps_eq23,
      hdiag, hD _ 1 0, hD _ 2 0, hD _ 3 0, hD _ 2 1, hD _ 3 1, hD _ 3 2] <;> ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.komar_epsilon_divergence
