import GEODESIC_ACTUAL_NORMAL_ENERGY
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace EMClassification
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)

def horizonLorentzRemove (e v : E) : E :=
  v - (g e v / g e e) • e

def horizonLorentzNormalize (v : E) : E :=
  (Real.sqrt |g v v|)⁻¹ • v

theorem horizonLorentzRemove_self {e : E} (he : g e e ≠ 0) (v : E) :
    g e (horizonLorentzRemove g e v) = 0 := by
  unfold horizonLorentzRemove
  rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ he,sub_self]

theorem horizonLorentzRemove_preserve {e f v : E} (he : g f e = 0) (hv : g f v = 0) :
    g f (horizonLorentzRemove g e v) = 0 := by
  unfold horizonLorentzRemove
  rw [map_sub,map_smul,smul_eq_mul,he,hv,mul_zero,sub_zero]

theorem horizonLorentzRemove_fix {e v : E} (hv : g e v = 0) :
    horizonLorentzRemove g e v = v := by
  simp only [horizonLorentzRemove,hv,zero_div,zero_smul,sub_zero]

theorem horizonLorentzNormalize_ortho_left {e v : E} (hv : g e v = 0) :
    g e (horizonLorentzNormalize g v) = 0 := by
  rw [horizonLorentzNormalize,map_smul,smul_eq_mul,hv,mul_zero]

theorem horizonLorentzNormalize_ortho_right {e v : E} (hv : g v e = 0) :
    g (horizonLorentzNormalize g v) e = 0 := by
  rw [horizonLorentzNormalize,map_smul,LinearMap.smul_apply,smul_eq_mul,hv,mul_zero]

theorem horizonLorentzNormalize_pos {v : E} (hv : 0 < g v v) :
    g (horizonLorentzNormalize g v) (horizonLorentzNormalize g v) = 1 := by
  have hs := Real.sqrt_pos.mpr hv
  have hsq := Real.sq_sqrt hv.le
  unfold horizonLorentzNormalize
  rw [abs_of_pos hv]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  field_simp [hs.ne']
  nlinarith only [hsq]

theorem horizonLorentzNormalize_neg {v : E} (hv : g v v < 0) :
    g (horizonLorentzNormalize g v) (horizonLorentzNormalize g v) = -1 := by
  have hs := Real.sqrt_pos.mpr (neg_pos.mpr hv)
  have hsq := Real.sq_sqrt (neg_nonneg.mpr hv.le)
  unfold horizonLorentzNormalize
  rw [abs_of_neg hv]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  field_simp [hs.ne']
  nlinarith only [hsq]

/-- Explicit indefinite Gram–Schmidt along one timelike and then
three spacelike seeds; the signs of the raw pivots are later
obtained from their actual reference values by continuity. -/
theorem horizonLorentz_explicit_four_frame
    (q₀ q₁ q₂ q₃ : E) (ht : g q₀ q₀ < 0) :
    let e₀ := horizonLorentzNormalize g q₀
    let v₁ := horizonLorentzRemove g e₀ q₁
    let e₁ := horizonLorentzNormalize g v₁
    let v₂ := horizonLorentzRemove g e₁ (horizonLorentzRemove g e₀ q₂)
    let e₂ := horizonLorentzNormalize g v₂
    let v₃ := horizonLorentzRemove g e₂ (horizonLorentzRemove g e₁ (horizonLorentzRemove g e₀ q₃))
    let e₃ := horizonLorentzNormalize g v₃
    0 < g v₁ v₁ → 0 < g v₂ v₂ → 0 < g v₃ v₃ →
    g e₀ e₀ = -1 ∧ g e₁ e₁ = 1 ∧ g e₂ e₂ = 1 ∧ g e₃ e₃ = 1 ∧
    g e₀ e₁ = 0 ∧ g e₀ e₂ = 0 ∧ g e₀ e₃ = 0 ∧
    g e₁ e₂ = 0 ∧ g e₁ e₃ = 0 ∧ g e₂ e₃ = 0 := by
  let e₀ := horizonLorentzNormalize g q₀
  let v₁ := horizonLorentzRemove g e₀ q₁
  let e₁ := horizonLorentzNormalize g v₁
  let v₂ := horizonLorentzRemove g e₁ (horizonLorentzRemove g e₀ q₂)
  let e₂ := horizonLorentzNormalize g v₂
  let v₃ := horizonLorentzRemove g e₂ (horizonLorentzRemove g e₁ (horizonLorentzRemove g e₀ q₃))
  let e₃ := horizonLorentzNormalize g v₃
  dsimp only
  intro h₁ h₂ h₃
  have h00 : g e₀ e₀ = -1 := horizonLorentzNormalize_neg g ht
  have h11 : g e₁ e₁ = 1 := horizonLorentzNormalize_pos g h₁
  have h22 : g e₂ e₂ = 1 := horizonLorentzNormalize_pos g h₂
  have h33 : g e₃ e₃ = 1 := horizonLorentzNormalize_pos g h₃
  have h₀n : g e₀ e₀ ≠ 0 := by rw [h00]; norm_num
  have h₁n : g e₁ e₁ ≠ 0 := by rw [h11]; norm_num
  have h₂n : g e₂ e₂ ≠ 0 := by rw [h22]; norm_num
  have h01 : g e₀ e₁ = 0 :=
    horizonLorentzNormalize_ortho_left g (horizonLorentzRemove_self g h₀n q₁)
  have h02 : g e₀ e₂ = 0 :=
    horizonLorentzNormalize_ortho_left g
      (horizonLorentzRemove_preserve g h01 (horizonLorentzRemove_self g h₀n q₂))
  have h12 : g e₁ e₂ = 0 :=
    horizonLorentzNormalize_ortho_left g (horizonLorentzRemove_self g h₁n _)
  have h03 : g e₀ e₃ = 0 :=
    horizonLorentzNormalize_ortho_left g
      (horizonLorentzRemove_preserve g h02
        (horizonLorentzRemove_preserve g h01 (horizonLorentzRemove_self g h₀n q₃)))
  have h13 : g e₁ e₃ = 0 :=
    horizonLorentzNormalize_ortho_left g
      (horizonLorentzRemove_preserve g h12 (horizonLorentzRemove_self g h₁n _))
  have h23 : g e₂ e₃ = 0 :=
    horizonLorentzNormalize_ortho_left g (horizonLorentzRemove_self g h₂n _)
  exact ⟨h00,h11,h22,h33,h01,h02,h03,h12,h13,h23⟩

end
end EMClassification
#print axioms EMClassification.horizonLorentz_explicit_four_frame
