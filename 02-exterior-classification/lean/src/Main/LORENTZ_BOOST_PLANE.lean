import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace EMClassification.LorentzBoost

def planeForm (p : ℝ × ℝ) : ℝ := -p.1^2 + p.2^2

def planePair (p q : ℝ × ℝ) : ℝ := -p.1*q.1+p.2*q.2

def boost (g s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (g*p.1+s*p.2,s*p.1+g*p.2)

/-- This is the exact Lorentz plane used in the recurrent horizon
    proof. Extension by the identity in the screen directions
    preserves the original Lorentz bilinear form. -/
theorem preserves_planeForm (g s : ℝ) (h : g^2-s^2 = 1) (p : ℝ × ℝ) :
    planeForm (boost g s p) = planeForm p := by
  calc
    _ = (g^2-s^2)*planeForm p := by unfold planeForm boost; ring
    _ = _ := by rw [h,one_mul]

theorem preserves_planePair (g s : ℝ) (h : g^2-s^2 = 1) (p q : ℝ × ℝ) :
    planePair (boost g s p) (boost g s q) = planePair p q := by
  calc
    _ = (g^2-s^2)*planePair p q := by unfold planePair boost; ring
    _ = _ := by rw [h,one_mul]

theorem inverse_boost (g s : ℝ) (h : g^2-s^2 = 1) (p : ℝ × ℝ) :
    boost g (-s) (boost g s p) = p := by
  apply Prod.ext
  · change g*(g*p.1+s*p.2)+(-s)*(s*p.1+g*p.2) = p.1
    calc
      _ = (g^2-s^2)*p.1 := by ring
      _ = _ := by rw [h,one_mul]
  · change -s*(g*p.1+s*p.2)+g*(s*p.1+g*p.2) = p.2
    calc
      _ = (g^2-s^2)*p.2 := by ring
      _ = _ := by rw [h,one_mul]

theorem positive_null_eigenvalue (g s : ℝ) (hg : 1 ≤ g) (hs : 0 ≤ s)
    (h : g^2-s^2 = 1) : 0 < g+s ∧ g-s = (g+s)⁻¹ := by
  have hp : 0 < g+s := by linarith only [hg,hs]
  have e : (g-s)*(g+s) = 1 := by nlinarith only [h]
  refine ⟨hp, ?_⟩
  calc
    g-s = (g-s)*((g+s)*(g+s)⁻¹) := by rw [mul_inv_cancel₀ hp.ne',mul_one]
    _ = ((g-s)*(g+s))*(g+s)⁻¹ := by rw [mul_assoc]
    _ = (g+s)⁻¹ := by rw [e,one_mul]

theorem null_ray_scaling (g s : ℝ) (hg : 1 ≤ g) (hs : 0 ≤ s)
    (h : g^2-s^2 = 1) :
    boost g s (1,1) = (g+s,g+s) ∧
    boost g s (1,-1) = ((g+s)⁻¹,-(g+s)⁻¹) := by
  obtain ⟨_,e⟩ := positive_null_eigenvalue g s hg hs h
  rw [←e]
  constructor <;> apply Prod.ext <;> simp [boost] <;> ring

end EMClassification.LorentzBoost

#print axioms EMClassification.LorentzBoost.preserves_planeForm
#print axioms EMClassification.LorentzBoost.preserves_planePair
#print axioms EMClassification.LorentzBoost.inverse_boost
#print axioms EMClassification.LorentzBoost.positive_null_eigenvalue
#print axioms EMClassification.LorentzBoost.null_ray_scaling
