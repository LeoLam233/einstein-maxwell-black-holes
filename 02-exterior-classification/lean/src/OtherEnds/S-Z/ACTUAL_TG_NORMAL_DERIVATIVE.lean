import RAY_ACTUAL_AREA_BASIS_FACTOR
import Mathlib.Tactic.Ring
namespace EMClassification
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Read the derivative of the original normalized generator from the
same induced metric h and original Weingarten row K(W,·). Here dv is
the genuine spatial covariant derivative, not a Euclidean approximation. -/
theorem other_end_normalized_generator_derivative_from_actual_tangent_row
    (h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hSym : ∀ a b, h a b = h b a)
    (hPos : ∀ a ≠ 0, 0 < h a a)
    (v dv k : V) (hv : h v v = 1) (hdv : h dv v = 0)
    (hTG : ∀ X, h X v = 0 → h dv X = -h k X) :
    dv = -k + (h k v) • v := by
  let z := dv+k-(h k v) • v
  have hzv : h z v = 0 := by
    dsimp [z]
    simp only [map_sub,LinearMap.sub_apply,map_add,LinearMap.add_apply,map_smul,
      LinearMap.smul_apply,smul_eq_mul,hv,hdv]
    ring
  have hzz : h z z = 0 := by
    change h (dv+k-(h k v) • v) z = 0
    simp only [map_sub,LinearMap.sub_apply,map_add,LinearMap.add_apply,map_smul,
      LinearMap.smul_apply,smul_eq_mul,hTG z hzv,hSym v z,hzv]
    ring
  have hz : z = 0 := by
    by_contra hn
    exact (ne_of_gt (hPos z hn)) hzz
  calc
    dv = z + (-k+(h k v) • v) := by dsimp [z]; abel
    _ = -k + (h k v) • v := by rw [hz,zero_add]

end
end EMClassification
#print axioms EMClassification.other_end_normalized_generator_derivative_from_actual_tangent_row