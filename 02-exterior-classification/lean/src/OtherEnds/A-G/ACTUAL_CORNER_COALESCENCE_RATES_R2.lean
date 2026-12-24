import TOD6_OTHER_END_ACTUAL_TG_NORMAL_DERIVATIVE
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
namespace EMClassification
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Same K Weingarten row on both future-normal boundary cuts gives
the exact derivative of the squared coalescence gap of the two normals. -/
theorem other_end_actual_corner_gap_square_logarithmic_rate
    (h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hSym : ∀ u v, h u v = h v u)
    (v w k : V) (hv : h v v = 1) (hw : h w w = 1) :
    let Dv := -k+(h k v) • v
    let Dw := -k+(h k w) • w
    h (v-w) (v-w) = 2-2*h v w ∧
      h (v+w) (v+w) = 4-h (v-w) (v-w) ∧
      -2*(h Dv w + h v Dw) = (h (v-w) (v-w)) * h k (v+w) := by
  dsimp only
  simp only [map_add,map_sub,map_neg,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.neg_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,hv,hw,hSym w v,hSym v k]
  constructor
  · ring
  constructor <;> ring

/-- The two actual normal axes span the normal plane of the physical
corner curve; equal normal accelerations eliminate their difference axis. -/
theorem other_end_actual_corner_acceleration_from_same_two_normal_rows
    (h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hSym : ∀ u v, h u v = h v u)
    (v w a : V) (κ : ℝ)
    (hv : h v v = 1) (hw : h w w = 1)
    (hSum : h (v+w) (v+w) ≠ 0) (hDif : h (v-w) (v-w) ≠ 0)
    (hPlane : ∃ b c : ℝ, a = b • (v+w)+c • (v-w))
    (hV : h a v = κ) (hW : h a w = κ) :
    a = (2*κ/h (v+w) (v+w)) • (v+w) := by
  obtain ⟨b,c,hbc⟩ := hPlane
  have hOrth : h (v+w) (v-w) = 0 := by
    simp only [map_add,map_sub,LinearMap.add_apply,hv,hw,hSym w v]
    ring
  have hSumRead : h a (v+w) = 2*κ := by rw [map_add,hV,hW]; ring
  have hDifRead : h a (v-w) = 0 := by rw [map_sub,hV,hW,sub_self]
  have hForm (y : V) : h a y = b*h (v+w) y+c*h (v-w) y := by
    rw [hbc,map_add,LinearMap.add_apply,map_smul,map_smul,
      LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  rw [hForm,hOrth,mul_zero,zero_add] at hDifRead
  rw [hForm,hSym (v-w) (v+w),hOrth,mul_zero,add_zero] at hSumRead
  have hc : c = 0 := (mul_eq_zero.mp hDifRead).resolve_right hDif
  have hb : b = 2*κ/h (v+w) (v+w) := (eq_div_iff hSum).mpr hSumRead
  rw [hbc,hb,hc,zero_smul,add_zero]

end
end EMClassification
#print axioms EMClassification.other_end_actual_corner_gap_square_logarithmic_rate
#print axioms EMClassification.other_end_actual_corner_acceleration_from_same_two_normal_rows