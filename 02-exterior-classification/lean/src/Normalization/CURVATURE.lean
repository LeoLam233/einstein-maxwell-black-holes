import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set Function
open scoped BigOperators
namespace EMClassification

abbrev KillingTailCurvature := Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ

/-- In the orthonormal initial frame, the Ricci contraction reads
every two-normal curvature slot from the three purely spatial slots
and the corresponding spatial Ricci component. -/
theorem killingTail_curvature_doubleNormal_bound (Rm : KillingTailCurvature)
    (Ric : Fin 4 → Fin 4 → ℝ) (Csp Cr : ℝ)
    (hsp : ∀ i j k l : Fin 3, |Rm i.succ j.succ k.succ l.succ| ≤ Csp)
    (hr : ∀ i j : Fin 3, |Ric i.succ j.succ| ≤ Cr)
    (hc : ∀ i j : Fin 3, Ric i.succ j.succ =
      -Rm 0 i.succ 0 j.succ + ∑ a : Fin 3, Rm a.succ i.succ a.succ j.succ) :
    ∀ i j : Fin 3, |Rm 0 i.succ 0 j.succ| ≤ Cr + 3*Csp := by
  intro i j
  let S := ∑ a : Fin 3, Rm a.succ i.succ a.succ j.succ
  have hh : Rm 0 i.succ 0 j.succ = S - Ric i.succ j.succ := by
    have he's := hc i j
    change Ric i.succ j.succ = -Rm 0 i.succ 0 j.succ + S at he's
    linarith only [he's]
  have hS : |S| ≤ 3*Csp := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      (∑ a : Fin 3, |Rm a.succ i.succ a.succ j.succ|) ≤ ∑ _ : Fin 3, Csp :=
        Finset.sum_le_sum (fun a _ => hsp a i a j)
      _ = _ := by simp
  rw [hh]
  have hh : |S-Ric i.succ j.succ| ≤ |S|+|Ric i.succ j.succ| := by
    simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le S 0 (Ric i.succ j.succ)
  exact hh.trans ((add_le_add hS (hr i j)).trans_eq (add_comm _ _))

/-- Gauss (spatial), Codazzi (single-normal), and Ricci-contraction
(double-normal) estimates control every curvature component. This
uses actual Lorentz-frame index patterns, not a separate bounded
full-curvature hypothesis. -/
theorem killingTail_curvature_slots_bound (Rm : KillingTailCurvature)
    (Ric : Fin 4 → Fin 4 → ℝ) (Csp Cm Cr : ℝ) (h0 : 0 ≤ Csp)
    (hanti₁ : ∀ a b c d, Rm a b c d = -Rm b a c d)
    (hanti₂ : ∀ a b c d, Rm a b c d = -Rm a b d c)
    (hswap : ∀ a b c d, Rm a b c d = Rm c d a b)
    (hsp : ∀ i j k l : Fin 3, |Rm i.succ j.succ k.succ l.succ| ≤ Csp)
    (hm : ∀ i j k : Fin 3, |Rm 0 i.succ j.succ k.succ| ≤ Cm)
    (hr : ∀ i j : Fin 3, |Ric i.succ j.succ| ≤ Cr)
    (hc : ∀ i j : Fin 3, Ric i.succ j.succ =
      -Rm 0 i.succ 0 j.succ + ∑ a : Fin 3, Rm a.succ i.succ a.succ j.succ) :
    ∀ a b c d : Fin 4, |Rm a b c d| ≤ max Csp (max Cm (Cr+3*Csp)) := by
  let C := max Csp (max Cm (Cr+3*Csp))
  have hd := killingTail_curvature_doubleNormal_bound Rm Ric Csp Cr hsp hr hc
  have hs' (a b c d : Fin 3) : |Rm a.succ b.succ c.succ d.succ| ≤ C :=
    (hsp a b c d).trans (le_max_left _ _)
  have hm' (a b c : Fin 3) : |Rm 0 a.succ b.succ c.succ| ≤ C :=
    (hm a b c).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hd' (a b : Fin 3) : |Rm 0 a.succ 0 b.succ| ≤ C :=
    (hd a b).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hh0 : 0 ≤ C := h0.trans (le_max_left _ _)
  have hA (c d : Fin 4) : |Rm 0 0 c d| ≤ C := by
    have hz : Rm 0 0 c d = 0 := by linarith only [hanti₁ 0 0 c d]
    simpa only [hz,abs_zero] using hh0
  have hB (a b : Fin 4) : |Rm a b 0 0| ≤ C := by
    rw [hswap]
    exact hA a b
  intro a b c d
  refine Fin.cases ?_ (fun a => ?_) a
  · refine Fin.cases (hA c d) (fun b => ?_) b
    refine Fin.cases ?_ (fun c => ?_) c
    · exact Fin.cases (hB 0 b.succ) (fun d => hd' b d) d
    · refine Fin.cases ?_ (fun d => hm' b c d) d
      rw [hanti₂,abs_neg]
      exact hd' b c
  · refine Fin.cases ?_ (fun b => ?_) b
    · rw [hanti₁,abs_neg]
      refine Fin.cases ?_ (fun c => ?_) c
      · exact Fin.cases (hB 0 a.succ) (fun d => hd' a d) d
      · refine Fin.cases ?_ (fun d => hm' a c d) d
        rw [hanti₂,abs_neg]
        exact hd' a c
    · refine Fin.cases ?_ (fun c => ?_) c
      · refine Fin.cases (hB a.succ b.succ) (fun d => ?_) d
        rw [hswap]
        exact hm' d a b
      · refine Fin.cases ?_ (fun d => hs' a b c d) d
        rw [hanti₂,abs_neg,hswap]
        exact hm' c a b

end EMClassification
#print axioms EMClassification.killingTail_curvature_doubleNormal_bound
#print axioms EMClassification.killingTail_curvature_slots_bound
