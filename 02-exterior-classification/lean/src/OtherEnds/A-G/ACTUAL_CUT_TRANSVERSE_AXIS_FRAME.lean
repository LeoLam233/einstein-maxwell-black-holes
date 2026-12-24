import DOC_ACTUAL_CUT_WRITTEN_LOCAL_INVERSE
import Mathlib.Tactic.FieldSimp
open Set Function
namespace EMClassification
noncomputable section
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem other_end_original_cut_tangent_plus_transverse_axis_equiv
    (L : E →L[ℝ] V) (hinj : Injective L) (k : V)
    (htr : ∀ x : E, L x ≠ k) (hd : Module.finrank ℝ (E × ℝ) = Module.finrank ℝ V) :
    ∃ B : (E × ℝ) ≃L[ℝ] V, ∀ z, B z = L z.1 + z.2 • k := by
  let D : (E × ℝ) →L[ℝ] V :=
    L.comp (ContinuousLinearMap.fst ℝ E ℝ) + (ContinuousLinearMap.snd ℝ E ℝ).smulRight k
  have hD (z : E × ℝ) : D z = L z.1 + z.2 • k := rfl
  have hZero (z : E × ℝ) (hz : D z = 0) : z = 0 := by
    rw [hD] at hz
    have ht : z.2 = 0 := by
      by_contra ht
      apply htr ((-(z.2⁻¹)) • z.1)
      have hL : L z.1 = -(z.2 • k) := eq_neg_of_add_eq_zero_left hz
      rw [map_smul,hL,smul_neg,smul_smul,neg_mul,inv_mul_cancel₀ ht,neg_one_smul,neg_neg]
    have hL : L z.1 = L 0 := by simpa only [ht,zero_smul,add_zero,map_zero] using hz
    exact Prod.ext (hinj hL) ht
  have hInj : Injective D := by
    intro z y h
    apply sub_eq_zero.mp
    exact hZero (z-y) (by rw [map_sub,h,sub_self])
  have hSur : Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=D.toLinearMap) hd).mp hInj
  exact ⟨(LinearEquiv.ofBijective D.toLinearMap ⟨hInj,hSur⟩).toContinuousLinearEquiv,hD⟩

end
end EMClassification
#print axioms EMClassification.other_end_original_cut_tangent_plus_transverse_axis_equiv