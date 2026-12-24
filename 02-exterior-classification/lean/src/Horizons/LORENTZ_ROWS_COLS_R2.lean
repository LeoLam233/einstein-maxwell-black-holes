import TOD6_HORIZON_LORENTZ_FRAME_SQUARE_R2
import TOD6_HORIZON_LORENTZ_MATRIX_NORM_R4

open Set Function
open scoped BigOperators
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Lorentz isometry in an original pair of orthonormal frames.
The timelike inverse row and all column conditions are exact
consequences of isometry, with no Euclidean isometry assumption. -/
theorem horizon_lorentz_rows_columns_between
    (hDim : Module.finrank ℝ E = 4) (B C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hC : ∀ x y, C x y = C y x)
    (p q : Fin 4 → E)
    (hp : ∀ i j, B (p i) (p j) = if i = j then horizonLorentzFrameSign i else 0)
    (hq : ∀ i j, C (q i) (q j) = if i = j then horizonLorentzFrameSign i else 0)
    (L : E ≃ₗ[ℝ] E) (hL : ∀ x y, C (L x) (L y) = B x y) :
    let A := fun i j : Fin 4 => horizonLorentzFrameSign i * C (q i) (L (p j))
    (∑ i : Fin 3, A 0 i.succ ^ 2) = A 0 0 ^ 2 - 1 ∧
      ∀ j : Fin 4, (∑ i : Fin 3, A i.succ j ^ 2) =
          A 0 j ^ 2 + if j = 0 then -1 else 1 := by
  let A := fun i j : Fin 4 => horizonLorentzFrameSign i * C (q i) (L (p j))
  have hSq (i j : Fin 4) : A i j^2 = C (q i) (L (p j))^2 := by
    change (horizonLorentzFrameSign i * C (q i) (L (p j)))^2 = _
    rw [mul_pow,pow_two,horizonLorentzFrameSign_mul,one_mul]
  refine ⟨?_,?_⟩
  · have h := horizon_lorentz_frame_square_read hDim B p hp (L.symm (q 0))
    have he (i : Fin 4) : B (p i) (L.symm (q 0)) = C (q 0) (L (p i)) := by
      rw [← hL,L.apply_symm_apply,hC]
    have hNum : B (L.symm (q 0)) (L.symm (q 0)) = -1 := by
      rw [← hL,L.apply_symm_apply,hq]
      norm_num [horizonLorentzFrameSign]
    simp only [hNum,he,← hSq] at h
    change (∑ i : Fin 3, A 0 i.succ ^ 2) = A 0 0 ^ 2 - 1
    linarith only [h]
  · intro j
    have h := horizon_lorentz_frame_square_read hDim C q hq (L (p j))
    rw [hL,hp,ite_eq_left rfl] at h
    simp only [← hSq] at h
    change (∑ i : Fin 3, A i.succ j ^ 2) = A 0 j ^ 2 + horizonLorentzFrameSign j
    linarith only [h]

end
end EMClassification
#print axioms EMClassification.horizon_lorentz_rows_columns_between

