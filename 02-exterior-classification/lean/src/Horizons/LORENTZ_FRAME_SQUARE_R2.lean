import TOD6_HORIZON_LORENTZ_FRAME_EXPANSION

open Set Function
open scoped BigOperators
namespace EMClassification
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

def horizonLorentzFrameSign (i : Fin 4) : ℝ := if i = 0 then -1 else 1

theorem horizonLorentzFrameSign_mul (i : Fin 4) :
    horizonLorentzFrameSign i * horizonLorentzFrameSign i = 1 := by
  unfold horizonLorentzFrameSign
  split <;> norm_num

/-- Squared length from the true Lorentz frame coordinates, in
exactly the signed form needed for row/column bounds. -/
theorem horizon_lorentz_frame_square_read
    (hDim : Module.finrank ℝ E = 4) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (q : Fin 4 → E)
    (hB : ∀ i j, B (q i) (q j) = if i = j then horizonLorentzFrameSign i else 0)
    (x : E) :
    B x x = -(B (q 0) x)^2 + ∑ i : Fin 3, B (q i.succ) x ^ 2 := by
  have hEx := horizon_lorentz_frame_expansion hDim B q horizonLorentzFrameSign
    horizonLorentzFrameSign_mul hB x
  calc
    B x x = B (∑ i : Fin 4, (horizonLorentzFrameSign i * B (q i) x) • q i) x :=
      congrArg (fun y => B y x) hEx.symm
    _ = ∑ i : Fin 4, horizonLorentzFrameSign i * (B (q i) x)^2 := by
      simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Fin.sum_univ_succ]
      simp [horizonLorentzFrameSign]

end
end EMClassification
#print axioms EMClassification.horizon_lorentz_frame_square_read

