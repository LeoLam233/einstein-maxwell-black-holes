import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The regular part of the blown-up harmonic factor in the original
signed Majumdar–Papapetrou collar, at one actual centre. -/
def mpCollarRegular (m h₀ r h₁ : ℝ) := m + r*h₀+r^2*h₁

def mpCollarLeading (m h₀ r : ℝ) := m+r*h₀

/-- The radial metric coefficient of C30R §9 extends without a
division by r, and the extension has the exact centre value. -/
def mpCollarRadialCoefficient (m h₀ r h₁ : ℝ) :=
  let A := mpCollarRegular m h₀ r h₁
  let B := mpCollarLeading m h₀ r
  h₁*(A+B)*(A^2+B^2)/A^2

theorem mpCollarRadialCoefficient_read (m h₀ r h₁ : ℝ)
    (hr : r ≠ 0) (hA : mpCollarRegular m h₀ r h₁ ≠ 0) :
    let H₀ := m/r+h₀
    let H := H₀+r*h₁
    H^2-H₀^4/H^2 = mpCollarRadialCoefficient m h₀ r h₁ := by
  let A := mpCollarRegular m h₀ r h₁
  let B := mpCollarLeading m h₀ r
  have hH₀ : m/r+h₀ = B/r := by
    dsimp only [B,mpCollarLeading]
    field_simp [hr]
  have hH : m/r+h₀+r*h₁ = A/r := by
    dsimp only [A,mpCollarRegular]
    field_simp [hr]
  change (m/r+h₀+r*h₁)^2-(m/r+h₀)^4/(m/r+h₀+r*h₁)^2 =
    h₁*(A+B)*(A^2+B^2)/A^2
  rw [hH,hH₀]
  have he : A-B = r^2*h₁ := by
    dsimp [A,B,mpCollarRegular,mpCollarLeading]
    ring
  have hfac : A^4-B^4 = r^2*(h₁*(A+B)*(A^2+B^2)) := by
    calc
      A^4-B^4 = (A-B)*(A+B)*(A^2+B^2) := by ring
      _ = _ := by rw [he]; ring
  have ha : A ≠ 0 := hA
  field_simp [hr,ha]
  linear_combination hfac

theorem mpCollarRadialCoefficient_zero (m h₀ h₁ : ℝ) (hm : m ≠ 0) :
    mpCollarRadialCoefficient m h₀ 0 h₁ = 4*m*h₁ := by
  simp only [mpCollarRadialCoefficient,mpCollarRegular,mpCollarLeading,zero_mul,add_zero]
  field_simp [hm]
  ring

/-- Along any smooth angular/radial parameter, the same extension is
smooth at the root. Positivity of the physical centre mass supplies
the sole nonzero denominator at r=0. -/
theorem mpCollarRadialCoefficient_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : WithTop ℕ∞}
    (m h₀ : ℝ) {r h₁ : E → ℝ} {x : E}
    (hr : ContDiffAt ℝ n r x) (hh : ContDiffAt ℝ n h₁ x) (hr₀ : r x = 0)
    (hm : m ≠ 0) :
    ContDiffAt ℝ n (fun y => mpCollarRadialCoefficient m h₀ (r y) (h₁ y)) x := by
  let A := fun y => mpCollarRegular m h₀ (r y) (h₁ y)
  let B := fun y => mpCollarLeading m h₀ (r y)
  have hA : ContDiffAt ℝ n A x :=
    (contDiffAt_const.add (hr.mul contDiffAt_const)).add ((hr.pow 2).mul hh)
  have hB : ContDiffAt ℝ n B x := contDiffAt_const.add (hr.mul contDiffAt_const)
  have hA0 : A x ≠ 0 := by simp [A,mpCollarRegular,hr₀,hm]
  exact ((hh.mul (hA.add hB)).mul ((hA.pow 2).add (hB.pow 2))).div
    (hA.pow 2) (pow_ne_zero _ hA0)

end
end EMClassification
#print axioms EMClassification.mpCollarRadialCoefficient_read
#print axioms EMClassification.mpCollarRadialCoefficient_zero
#print axioms EMClassification.mpCollarRadialCoefficient_contDiffAt
