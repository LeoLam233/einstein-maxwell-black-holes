import TOD6_OTHER_END_ACTUAL_SWEPT_CUT_PROJECTION_FROM_SPD
open Set Function
namespace EMClassification
noncomputable section
variable {V E : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup E] [Module ℝ E]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]

/-- Read the normalized true null direction in its given original
cut tangent plane and physical unit normal, with exact unit spatial
length. The time coefficient comes from the same metric pairing. -/
theorem other_end_actual_normalized_null_has_unique_same_cut_spatial_vector
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ u v, B u v = B v u)
    (J : E →ₗ[ℝ] V) (n k : V)
    (hn : B n n = -1) (hO : ∀ w, B n (J w) = 0)
    (hPos : ∀ w ≠ 0, 0 < B (J w) (J w))
    (hDim : Module.finrank ℝ (ℝ × E) = Module.finrank ℝ V)
    (hk : B k k = 0) (hkn : B n k = -1) :
    ∃! v : E, k = n + J v ∧ B (J v) (J v) = 1 := by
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
  obtain ⟨z,hz⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=C) hDim).mp hInj k
  have hzt : z.1 = 1 := by
    have h := (hCZ z).symm.trans ((congrArg (B n) hz).trans hkn)
    exact neg_injective h
  have hk' : k = n+J z.2 := by simpa only [hC,hzt,one_smul] using hz.symm
  have hS : B (J z.2) (J z.2) = 1 := by
    simp only [hk',map_add,LinearMap.add_apply,hn,hO,hB (J z.2) n] at hk
    linarith
  refine ⟨z.2,⟨hk',hS⟩,?_⟩
  intro v hv
  exact hJ (add_left_cancel (hv.1.symm.trans hk'))

end
end EMClassification
#print axioms EMClassification.other_end_actual_normalized_null_has_unique_same_cut_spatial_vector
