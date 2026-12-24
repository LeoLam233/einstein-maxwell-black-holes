import TOD6_OTHER_END_ACTUAL_NORMALIZED_CORNER_NULL_READS_ORIGINAL_CUT_SHIFT_R2

open Function
namespace EMClassification
noncomputable section
variable {E V : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

/-- The native end normal and its actual spatial differential give an
invertible split, without selecting a new asymptotic frame. -/
theorem other_end_actual_normal_and_spatial_map_form_linear_equiv
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J : E →ₗ[ℝ] V) (n : V)
    (hn : B n n = -1) (hO : ∀ w, B n (J w) = 0)
    (hPos : ∀ w ≠ 0, 0 < B (J w) (J w))
    (hDim : Module.finrank ℝ (ℝ × E) = Module.finrank ℝ V) :
    ∃ C : (ℝ × E) ≃ₗ[ℝ] V, ∀ z, C z = z.1 • n+J z.2 := by
  have hJ : Injective J := by
    intro u v huv
    by_contra hz
    have hp := hPos (u-v) (sub_ne_zero.mpr hz)
    rw [map_sub,huv,sub_self,map_zero] at hp
    exact (lt_irrefl 0) hp
  let C : (ℝ × E) →ₗ[ℝ] V :=
    (LinearMap.id.smulRight n).comp (LinearMap.fst ℝ ℝ E) + J.comp (LinearMap.snd ℝ ℝ E)
  have hC (z : ℝ × E) : C z = z.1 • n+J z.2 := rfl
  have hCZ (z : ℝ × E) : B n (C z) = -z.1 := by
    rw [hC,map_add,map_smul,smul_eq_mul,hn,hO,mul_neg_one,add_zero]
  have hInj : Injective C := by
    intro z w he
    have hzt : z.1 = w.1 := by
      have h := congrArg (B n) he
      rw [hCZ,hCZ] at h
      exact neg_injective h
    have hzw : J z.2 = J w.2 := by
      rw [hC,hC,hzt] at he
      exact add_left_cancel he
    exact Prod.ext hzt (hJ hzw)
  exact ⟨LinearEquiv.ofBijective C ⟨hInj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=C) hDim).mp hInj⟩,hC⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_normal_and_spatial_map_form_linear_equiv