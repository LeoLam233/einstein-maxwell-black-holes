import TOD6_OTHER_END_ACTUAL_NATIVE_NULL_CONSTRAINT_CUT_ROWS_R2
import Mathlib.Tactic.Linarith
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The pair of the same future-normalized null lines and the same
skew field A has equal pairing on the active inward normals. This
applies to A=L and to A=⋆L without a separate sign choice for the
second side. -/
theorem other_end_actual_skew_on_two_future_null_lines_has_same_inward_pairing
    (B : V →L[ℝ] V →L[ℝ] ℝ) (A : V →L[ℝ] V)
    (n : V) (J : X →L[ℝ] V) (v w : X) (b : ℝ)
    (hSym : ∀ x y, B x y = B y x)
    (hSkew : ∀ x y, B (A x) y = -B x (A y))
    (hn : B n n = -1) (hnJ : ∀ u, B n (J u) = 0)
    (hPlus : A (n+J v) = b • (n+J v))
    (hMinus : A (n+J w) = (-b) • (n+J w)) :
    B (A n) (J v) = b ∧ B (A n) (J (-w)) = b := by
  have h0 : B (A n) n = 0 := by
    have h := hSkew n n
    rw [hSym n (A n)] at h
    linarith
  have hPair (q : X) (t : ℝ) (hq : A (n+J q) = t • (n+J q)) :
      B (A n) (J q) = t := by
    have h := hSkew n (n+J q)
    have hnq : B n (n+J q) = -1 := by rw [map_add,hn,hnJ,add_zero]
    rw [hq,map_smul,smul_eq_mul,hnq,mul_neg_one,neg_neg,map_add,h0,zero_add] at h
    exact h
  refine ⟨hPair v b hPlus,?_⟩
  rw [map_neg,map_neg,hPair w (-b) hMinus,neg_neg]

end
end EMClassification
#print axioms EMClassification.other_end_actual_skew_on_two_future_null_lines_has_same_inward_pairing

