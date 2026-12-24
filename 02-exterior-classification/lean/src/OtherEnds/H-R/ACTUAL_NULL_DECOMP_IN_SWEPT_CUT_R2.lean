import TOD6_OTHER_END_ACTUAL_CUT_TRANSVERSE_AXIS_FRAME
import Mathlib.Tactic.FieldSimp
open Set Filter Function
namespace EMClassification
noncomputable section
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A future null direction of the same physical metric decomposes
in the actual written tangent plus the chosen unit future normal.
The normalized tangential part is unit in the induced form. -/
theorem other_end_actual_null_tangent_normalized_spatial_part_of_same_cut
    (D : E →L[ℝ] V) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hSym : ∀ x y, B x y = B y x)
    (hInj : Injective D)
    (hDim : Module.finrank ℝ (E × ℝ) = Module.finrank ℝ V)
    (n k : V) (hN : B n n = -1) (hOrth : ∀ u, B n (D u) = 0)
    (hK : B k k = 0) (hFuture : B n k < 0) :
    ∃ s > 0, ∃ u : E, k = s • n + D (s • u) ∧ B (D u) (D u) = 1 ∧
      ∀ w, B k (D w) = s * B (D u) (D w) := by
  have hTr (y : E) (hy : D y = n) : False := by
    have h := hOrth y
    rw [hy,hN] at h
    norm_num at h
  obtain ⟨A,hA⟩ := other_end_original_cut_tangent_plus_transverse_axis_equiv D hInj n hTr hDim
  let q := A.symm k
  let s := q.2
  let w := q.1
  have hEq : k = s • n + D w := by
    rw [add_comm]
    exact ((A.apply_symm_apply k).symm.trans (hA q))
  have hBs : B n k = -s := by
    rw [hEq,map_add,map_smul,hN,hOrth,smul_eq_mul,mul_neg_one,add_zero]
  have hs : 0 < s := by rw [hBs] at hFuture; linarith
  let u := s⁻¹ • w
  have hwu : s • u = w := by
    change s • (s⁻¹ • w) = w
    rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
  have hZero : B (D w) (D w) = s*s := by
    have h := hK
    rw [hEq] at h
    have hOrt : B (D w) n = 0 := (hSym (D w) n).trans (hOrth _)
    simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
      hN,hOrth,hOrt,mul_zero,mul_neg_one,zero_add,add_zero] at h
    linarith
  refine ⟨s,hs,u,by rwa [hwu],?_,?_⟩
  · change B (D (s⁻¹ • w)) (D (s⁻¹ • w)) = 1
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,hZero]
    field_simp [hs.ne']
  · intro y
    rw [hEq,←hwu]
    simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,hOrth,mul_zero,zero_add]

end
end EMClassification
#print axioms EMClassification.other_end_actual_null_tangent_normalized_spatial_part_of_same_cut