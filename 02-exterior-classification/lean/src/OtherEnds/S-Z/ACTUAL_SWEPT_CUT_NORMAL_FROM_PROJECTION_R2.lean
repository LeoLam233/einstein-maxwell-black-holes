import TOD6_OTHER_END_ACTUAL_SPACELIKE_NATIVE_FORM_NO_CORNER
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
namespace EMClassification
noncomputable section
variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]

/-- Subtract the genuine induced-metric tangential projection of the
actual future time direction. Its true orthogonal remainder is
strictly future timelike, so normalizing uses no coordinate sign. -/
theorem other_end_actual_unit_future_normal_from_spacelike_tangent_projection
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (D : E →ₗ[ℝ] V)
    (hSym : ∀ x y, B x y = B y x)
    (hPos : ∀ x ≠ 0, 0 < B (D x) (D x))
    (T : V) (hT : B T T < 0) (u : E)
    (hU : ∀ w, B T (D w) = B (D u) (D w)) :
    ∃ n : V, B n n = -1 ∧ B n T < 0 ∧ ∀ w, B n (D w) = 0 := by
  let z := T-D u
  have hO (w : E) : B z (D w) = 0 := by
    change B (T-D u) (D w) = 0
    rw [map_sub,LinearMap.sub_apply,hU,sub_self]
  have hNonneg : 0 ≤ B (D u) (D u) := by
    by_cases h : u = 0
    · simp [h]
    · exact (hPos u h).le
  have hZ : B z z = B T T - B (D u) (D u) := by
    change B (T-D u) (T-D u) = _
    simp only [map_sub,LinearMap.sub_apply,hU,hSym (D u) T]
    ring
  have hN : B z z < 0 := by rw [hZ]; linarith
  have hZT : B z T = B z z := by
    change B z T = B z (T-D u)
    rw [(B z).map_sub T (D u),hO,sub_zero]
  let s := Real.sqrt (-(B z z))
  have hs : 0 < s := Real.sqrt_pos.2 (neg_pos.mpr hN)
  have hSq : s*s = -(B z z) := Real.mul_self_sqrt (neg_nonneg.mpr hN.le)
  let n := s⁻¹ • z
  refine ⟨n,?_,?_,?_⟩
  · change B (s⁻¹ • z) (s⁻¹ • z) = -1
    rw [B.map_smul,LinearMap.smul_apply,smul_eq_mul,(B z).map_smul,smul_eq_mul]
    rw [show B z z = -(s*s) by linarith]
    field_simp [hs.ne']
  · change B (s⁻¹ • z) T < 0
    rw [B.map_smul,LinearMap.smul_apply,smul_eq_mul,hZT]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hs) hN
  · intro w
    change B (s⁻¹ • z) (D w) = 0
    rw [B.map_smul,LinearMap.smul_apply,smul_eq_mul,hO,mul_zero]

end
end EMClassification
#print axioms EMClassification.other_end_actual_unit_future_normal_from_spacelike_tangent_projection