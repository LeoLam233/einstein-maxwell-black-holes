import Mathlib.LinearAlgebra.Dimension.Finrank
import TOD6_HORIZON_LORENTZ_GRAM_FOUR_R2

open Set Function
open scoped BigOperators
namespace EMClassification
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- Pairing with the diagonal Lorentz frame gives exact coordinates,
including the minus sign on the timelike component. In four
dimensions the orthonormal vectors therefore give a full frame. -/
theorem horizon_lorentz_frame_expansion
    (hDim : Module.finrank ℝ E = 4) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (q : Fin 4 → E) (ε : Fin 4 → ℝ)
    (hε : ∀ i, ε i * ε i = 1)
    (hB : ∀ i j, B (q i) (q j) = if i = j then ε i else 0) :
    ∀ x, ∑ i : Fin 4, (ε i * B (q i) x) • q i = x := by
  let F : (Fin 4 → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ q
  have hRead (c : Fin 4 → ℝ) (i : Fin 4) :
      B (q i) (F c) = c i * ε i := by
    change B (q i) (Fintype.linearCombination ℝ q c) = _
    rw [Fintype.linearCombination_apply,map_sum]
    simp only [map_smul,smul_eq_mul,hB,mul_ite,mul_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · simp
  have hLeft (c : Fin 4 → ℝ) (i : Fin 4) : ε i * B (q i) (F c) = c i := by
    rw [hRead,mul_left_comm,hε,mul_one]
  have hi : Injective F := by
    intro x y h
    funext i
    rw [← hLeft x i,← hLeft y i,h]
  have hEq : Module.finrank ℝ (Fin 4 → ℝ) = Module.finrank ℝ E := by
    rw [hDim]
    simp
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=F) hEq).mp hi
  intro x
  obtain ⟨c,rfl⟩ := hs x
  simpa only [hLeft] using (Fintype.linearCombination_apply ℝ q c).symm

end
end EMClassification
#print axioms EMClassification.horizon_lorentz_frame_expansion

