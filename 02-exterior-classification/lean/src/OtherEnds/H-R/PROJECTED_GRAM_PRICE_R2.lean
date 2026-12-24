import RAY_ACTUAL_AREA_BASIS_FACTOR
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace EMClassification
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def otherEndGram2 (G : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (v w : V) : ℝ :=
  G v v*G w w-(G v w)^2

theorem other_end_projected_gram_jacobian_uniform_price
    (B Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hB : ∀ u v, B u v = B v u) (hQ : ∀ u v, Q u v = Q v u)
    (hBp : ∀ v ≠ 0, 0 < B v v) (hQp : ∀ v, 0 ≤ Q v v)
    (C : ℝ) (hC : 0 ≤ C) (hLe : ∀ v, Q v v ≤ C*B v v) (v w : V) :
    otherEndGram2 Q v w ≤ C^2*otherEndGram2 B v w := by
  by_cases hv : v = 0
  · subst v
    simp [otherEndGram2]
  have hab : 0 < B v v := hBp v hv
  let r := B v w/B v v
  let z := w-r • v
  have hexpand (G : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hG : ∀ u v, G u v = G v u) :
      G z z = G w w-2*r*G v w+r^2*G v v := by
    dsimp [z]
    simp only [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,hG w v]
    ring
  have hCross (G : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
      G v z = G v w-r*G v v := by
    simp [z]
  have hDet (G : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hG : ∀ u v, G u v = G v u) :
      otherEndGram2 G v z = otherEndGram2 G v w := by
    unfold otherEndGram2
    rw [hexpand G hG,hCross G]
    ring
  have hB0 : B v z = 0 := by
    rw [hCross B]
    dsimp [r]
    rw [div_mul_cancel₀ _ (ne_of_gt hab),sub_self]
  rw [←hDet Q hQ,←hDet B hB]
  unfold otherEndGram2
  rw [hB0]
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero]
  have hRight : 0 ≤ C*B z z := (hQp z).trans (hLe z)
  have hMono := mul_le_mul (hLe v) (hLe z) (hQp z) (mul_nonneg hC hab.le)
  nlinarith [sq_nonneg (Q v z)]

end
end EMClassification
#print axioms EMClassification.other_end_projected_gram_jacobian_uniform_price