import TOD6_HORIZON_LORENTZ_FRAME_SQUARE_R2

open Set Function
open scoped BigOperators
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Unit spacelike vectors orthogonal to this timelike axis are
uniformly bounded in the written Euclidean norm when the spatial
frame is uniformly bounded. Applies to both boost and screen axes. -/
theorem horizon_spatial_unit_frame_bound
    (hDim : Module.finrank ℝ E = 4) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (q : Fin 4 → E)
    (hB : ∀ i j, B (q i) (q j) = if i = j then horizonLorentzFrameSign i else 0)
    {C : ℝ} (hC : ∀ i, ‖q i‖ ≤ C) (v : E) (ht : B (q 0) v = 0) (hv : B v v = 1) :
    ‖v‖ ≤ 3*C := by
  have hSq := horizon_lorentz_frame_square_read hDim B q hB v
  rw [ht,hv] at hSq
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),neg_zero,zero_add] at hSq
  have hA (i : Fin 3) : |B (q i.succ) v| ≤ 1 := by
    have hi := Finset.single_le_sum (f:=fun j : Fin 3 => B (q j.succ) v ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [← hSq,← sq_abs] at hi
    by_contra hn
    have hLt := lt_of_not_ge hn
    have hP := mul_pos (sub_pos.mpr hLt) (show 0 < |B (q i.succ) v| + 1 by positivity)
    nlinarith only [hi,hP]
  have hExp := horizon_lorentz_frame_expansion hDim B q horizonLorentzFrameSign
    horizonLorentzFrameSign_mul hB v
  rw [Fin.sum_univ_succ] at hExp
  simp only [ht,mul_zero,zero_smul,zero_add,horizonLorentzFrameSign,Fin.succ_ne_zero,
    ite_false,one_mul] at hExp
  calc
    _ = ‖∑ i : Fin 3, B (q i.succ) v • q i.succ‖ := congrArg norm hExp.symm
    _ ≤ ∑ i : Fin 3, ‖B (q i.succ) v • q i.succ‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, C := Finset.sum_le_sum (fun i _ => by
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (hA i) (norm_nonneg _)).trans (by simpa only [one_mul] using hC i.succ))
    _ = _ := by simp

end
end EMClassification
#print axioms EMClassification.horizon_spatial_unit_frame_bound


