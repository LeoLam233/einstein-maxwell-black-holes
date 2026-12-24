import TOD6_HORIZON_MOSER_SAME_POWER_SOBOLEV_ENERGY_R3
import TOD6_HORIZON_MOSER_ACTUAL_FACTORS_R3

namespace EMClassification
noncomputable section

/-- The original p⁴/gap² price, not an arbitrary growth sequence.
All constants depend only on fixed coefficient and cutoff bounds. -/
theorem horizon_moser_power_energy_price
    {c J C M K : ℝ} (hc : 0 < c) (hJ : 0 ≤ J) (hC : 0 ≤ C)
    (p g : ℝ) (hp : 1 ≤ p) (hg : 0 < g) (hg₁ : g ≤ 1) :
    let A := (C+J)/c+J^2/c^2
    let B := 2+4*M^2/c^2+J/c
    let Cs := A+B*(2*K)^2
    (p^2/c)*(C+J+(p*J)^2/c)+(2+(p^2/c)*(4*M^2/c+J))*(2*K/g)^2
      ≤ Cs*p^4/g^2 := by
  dsimp only
  let A := (C+J)/c+J^2/c^2
  let B := 2+4*M^2/c^2+J/c
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  have hp₂ : 1 ≤ p^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ p+1 by positivity)]
  have hp₄ : p^2 ≤ p^4 := by
    rw [show p^4 = (p^2)^2 by ring]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp₂) (sq_nonneg p)]
  have hg₂ : g^2 ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hg₁) (show 0 ≤ g+1 by positivity)]
  have hgD : 0 < g^2 := sq_pos_of_pos hg
  have hA₁ : (p^2/c)*(C+J+(p*J)^2/c) ≤ A*p^4 := by
    calc
      _ = p^2*((C+J)/c)+(J^2/c^2)*p^4 := by field_simp [hc.ne']
      _ ≤ p^4*((C+J)/c)+(J^2/c^2)*p^4 := add_le_add
        (mul_le_mul_of_nonneg_right hp₄ (by positivity)) le_rfl
      _ = _ := by dsimp [A]; ring
  have hB₁ : 2+(p^2/c)*(4*M^2/c+J) ≤ B*p^4 := by
    calc
      _ = 2+p^2*(4*M^2/c^2+J/c) := by field_simp [hc.ne']
      _ ≤ 2*p^4+p^4*(4*M^2/c^2+J/c) := add_le_add
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hp₂.trans hp₄) (show 0 ≤ (2:ℝ) by norm_num))
        (mul_le_mul_of_nonneg_right hp₄ (by positivity))
      _ = _ := by dsimp [B]; ring
  have hGap : A*p^4 ≤ A*p^4/g^2 := by
    apply (le_div_iff₀ hgD).2
    exact mul_le_of_le_one_right (mul_nonneg hA (pow_nonneg hp₀ _)) hg₂
  calc
    _ ≤ A*p^4 + (B*p^4)*(2*K/g)^2 :=
      add_le_add hA₁ (mul_le_mul_of_nonneg_right hB₁ (sq_nonneg _))
    _ ≤ A*p^4/g^2 + (B*p^4)*(2*K/g)^2 := add_le_add hGap le_rfl
    _ = _ := by rw [div_pow]; ring

end
end EMClassification
#print axioms EMClassification.horizon_moser_power_energy_price