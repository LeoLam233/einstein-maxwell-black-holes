import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! C30R L2996–3027 and L3083, L3133–3138. Exact scalar coefficient
algebra for the auxiliary stationary rotation. There is no division by
the stationary norm f or by a = sin θ. -/
namespace EMClassification.Tod3.StationaryTransform

noncomputable section

def denominator (U s : ℂ) : ℂ := U+s*(1-U)
def rotatedG (U s H : ℂ) : ℂ := (s-1)*H/(2*denominator U s)
def secondZ (U s a H : ℂ) : ℂ := -a*H/2-(-a*(1-U))*rotatedG U s H

/-- This is the actual coefficient identity multiplying each slot of
the original closed H in the second rotated complex two-form. -/
theorem exact_auxiliary_secondZ (U s a H : ℂ) (χ : denominator U s≠0) :
    secondZ U s a H=-a*H/(2*denominator U s) := by
  unfold secondZ rotatedG
  field_simp [χ]
  unfold denominator
  ring

theorem exact_auxiliary_dotG (U s a H : ℂ) (χ : denominator U s≠0) :
    ((-a*H/2)*denominator U s-((s-1)*H/2)*(-a*(1-U)))/(denominator U s)^2 =
      -a*H/(2*(denominator U s)^2) := by
  field_simp [χ]
  unfold denominator
  ring

/-- q₂ = a Φ₂′ - s, also at sin θ = 0. -/
theorem exact_auxiliary_second_q (U s a : ℂ) (χ : denominator U s≠0)
    (circle : a^2+s^2=1) :
    a*(-a*(1-U)/denominator U s)-s=1-(1+s)/denominator U s := by
  field_simp [χ]
  unfold denominator
  linear_combination (U-1)*circle

theorem exact_auxiliary_dot_secondZ (U s a H : ℂ) (χ : denominator U s≠0)
    (circle : a^2+s^2=1) :
    (-s*H*denominator U s-(-a*H)*(-a*(1-U)))/(2*(denominator U s)^2) =
      (1-(1+s)/denominator U s)*H/(2*denominator U s) := by
  field_simp [χ]
  unfold denominator
  linear_combination (U-1)*H*circle

theorem normalized_shifted_killing_coefficient (U Φ : ℂ) {s f : ℝ}
    (h_f : f = 1-2*U.re+Complex.normSq Φ) :
    (1+(s:ℂ))-star (denominator U s)+(1-(s:ℂ))*(Complex.normSq Φ : ℂ) =
      denominator U s+(1-(s:ℂ))*(f:ℂ) := by
  rw [h_f]
  unfold denominator
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

#print axioms exact_auxiliary_secondZ
#print axioms exact_auxiliary_dotG
#print axioms exact_auxiliary_second_q
#print axioms exact_auxiliary_dot_secondZ
#print axioms normalized_shifted_killing_coefficient

end
end EMClassification.Tod3.StationaryTransform
