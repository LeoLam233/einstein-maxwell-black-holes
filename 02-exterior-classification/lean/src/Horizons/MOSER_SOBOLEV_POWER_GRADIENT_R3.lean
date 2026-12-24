import TOD6_HORIZON_MOSER_POWER_DERIV_R2

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The factor used in the three-dimensional Sobolev step is the same
true product η·W^(p/2). Its derivative-square estimate uses p even,
as in the original p=2·3^j iteration. -/
theorem horizon_moser_sobolev_power_gradient_bound
    {η W : E → ℝ} {x : E}
    (hη : DifferentiableAt ℝ η x) (hW : DifferentiableAt ℝ W x)
    (hηPos : 0 ≤ η x) (hWone : 1 ≤ W x)
    (n : ℕ)
    {Z : ℝ} (hZ : ‖fderiv ℝ W x‖ ≤ Z) :
    ‖fderiv ℝ (fun y => η y*W y^n) x‖^2 ≤
      2*(W x)^(2*n)*‖fderiv ℝ η x‖^2 +
        2*(n:ℝ)^2*(W x)^(2*n)*η x^2*Z^2 := by
  have hW₀ : 0 ≤ W x := (zero_le_one : (0:ℝ) ≤ 1).trans hWone
  have hHp : HasFDerivAt (fun y => W y^n)
      (((n:ℝ)*W x^(n-1)) • fderiv ℝ W x) x := by
    simpa only [nsmul_eq_mul] using hW.hasFDerivAt.pow n
  have hDer := (hη.hasFDerivAt.mul hHp).fderiv
  let A := (W x)^n*‖fderiv ℝ η x‖
  let B := η x*(n:ℝ)*(W x)^n*Z
  have hN : ‖fderiv ℝ (fun y => η y*W y^n) x‖ ≤ A+B := by
    change ‖fderiv ℝ (η * (fun y => W y^n)) x‖ ≤ A+B
    rw [hDer]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hηPos,
      abs_of_nonneg (pow_nonneg hW₀ _),
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hW₀ _))]
    have hPow : (W x)^(n-1) ≤ (W x)^n :=
      pow_le_pow_right₀ hWone (Nat.sub_le _ _)
    have hS := mul_le_mul hPow hZ (norm_nonneg _) (pow_nonneg hW₀ _)
    have hS' := mul_le_mul_of_nonneg_left hS (mul_nonneg hηPos (Nat.cast_nonneg n))
    dsimp [A,B]
    nlinarith only [hS']
  have hSq := pow_le_pow_left₀ (norm_nonneg _) hN 2
  have hSum : (A+B)^2 ≤ 2*A^2+2*B^2 := by nlinarith only [sq_nonneg (A-B)]
  refine hSq.trans (hSum.trans_eq ?_)
  dsimp [A,B]
  rw [show (W x)^(2*n) = ((W x)^n)^2 by rw [Nat.mul_comm,pow_mul]]
  ring

end
end EMClassification
#print axioms EMClassification.horizon_moser_sobolev_power_gradient_bound