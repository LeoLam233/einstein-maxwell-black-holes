import integration_tod3.PairedFluxActualSameUnitErnstPRatioFirst

/-! True asymptotic division in C30R L4476,L4530.
Here J=rU, F=rΦ, A=r²∂U and B=r²∂Φ: the scaled first
errors do not cost an additional radial power when inverting U. -/
namespace EMClassification.Tod3.SwitchedFlux
open Filter Function RestHarmonic RestNewton Tod4
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9000000

theorem actual_outer_quantitative_P_C_values_and_same_first_errors
    (J F A B β ν : ℂ) (η : ℝ) (η₀ : 0≤η) (η₁ : η≤1/2)
    (Jb : ‖J-1‖≤η) (Fb : ‖F-β‖≤η)
    (Ab : ‖A+ν‖≤η) (Bb : ‖B+β*ν‖≤η) (nub : ‖ν‖≤1) :
    ‖J⁻¹-1‖≤2*η ∧ ‖F/J-β‖≤2*(1+‖β‖)*η ∧
    ‖-A/J^2-ν‖≤16*η ∧ ‖(B-(F/J)*A)/J‖≤12*(1+‖β‖)*η := by
  let C := F/J
  have lo : 1/2≤‖J‖ := by
    have E := norm_sub_le 1 J
    rw [←norm_sub_rev J 1,norm_one] at E
    have D := norm_add_le (1-J) J
    rw [sub_add_cancel,norm_one,norm_sub_rev 1 J] at D
    linarith only [D,Jb,η₁]
  have Jn : 0<‖J‖ := lt_of_lt_of_le (by norm_num) lo
  have J0 : J≠0 := norm_pos_iff.mp Jn
  have Jup : ‖J‖≤3/2 := by
    have T := norm_add_le (J-1) (1:ℂ)
    rw [sub_add_cancel,norm_one] at T
    linarith only [T,Jb,η₁]
  have BAc : ‖A‖≤3/2 := by
    have T := norm_sub_le (A+ν) ν
    rw [add_sub_cancel_right] at T
    linarith only [T,Ab,nub,η₁]
  have invB : (‖J‖)⁻¹≤2 := by
    have H := (inv_le_inv₀ Jn (by norm_num : (0:ℝ)<1/2)).2 lo
    norm_num at H
    exact H
  have I : ‖J⁻¹-1‖≤2*η := by
    rw [show J⁻¹-1=(1-J)/J by field_simp [J0],norm_div,norm_sub_rev 1 J,div_eq_mul_inv]
    exact (mul_le_mul Jb invB (inv_nonneg.mpr Jn.le) η₀).trans_eq (mul_comm _ _)
  have Cb : ‖C-β‖≤2*(1+‖β‖)*η := by
    rw [show C-β=((F-β)-β*(J-1))/J by unfold C; field_simp [J0]; ring]
    have Q := norm_sub_le (F-β) (β*(J-1))
    rw [norm_mul] at Q
    have B' := mul_le_mul_of_nonneg_left Jb (norm_nonneg β)
    rw [norm_div,div_eq_mul_inv]
    have V : ‖(F-β)-β*(J-1)‖≤(1+‖β‖)*η := by nlinarith only [Q,B',Fb]
    exact (mul_le_mul V invB (inv_nonneg.mpr Jn.le) (by positivity)).trans_eq (by ring)
  have J₂ : ‖1-J^2‖≤3*η := by
    rw [show (1:ℂ)-J^2=(1-J)*(1+J) by ring,norm_mul,norm_sub_rev 1 J]
    have Q := norm_add_le (1:ℂ) J
    rw [norm_one] at Q
    exact (mul_le_mul Jb (show ‖1+J‖≤3 by linarith only [Q,Jup])
      (norm_nonneg _) η₀).trans_eq (mul_comm _ _)
  have E : ‖-A/J^2-ν‖≤16*η := by
    rw [show -A/J^2-ν= (-(A+ν)+ν*(1-J^2))/J^2 by field_simp [J0]; ring]
    have Q := norm_add_le (-(A+ν)) (ν*(1-J^2))
    rw [norm_neg,norm_mul] at Q
    have B' := mul_le_mul nub J₂ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
    have R : ‖-(A+ν)+ν*(1-J^2)‖≤4*η := by linarith only [Q,B',Ab]
    rw [norm_div,norm_pow,div_eq_mul_inv,←inv_pow]
    exact (mul_le_mul R (pow_le_pow_left₀ (inv_nonneg.mpr Jn.le) invB 2)
      (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have R : ‖(B-C*A)/J‖≤12*(1+‖β‖)*η := by
    rw [show (B-C*A)/J=((B+β*ν)-(C-β)*A-β*(A+ν))/J by ring]
    have D := (norm_sub_le ((B+β*ν)-(C-β)*A) (β*(A+ν))).trans
      (add_le_add_left (norm_sub_le (B+β*ν) ((C-β)*A)) _)
    rw [norm_mul,norm_mul] at D
    have B' := mul_le_mul Cb BAc (norm_nonneg _) (by positivity : 0≤2*(1+‖β‖)*η)
    have B'' := mul_le_mul_of_nonneg_left Ab (norm_nonneg β)
    have S : ‖(B+β*ν)-(C-β)*A-β*(A+ν)‖≤6*(1+‖β‖)*η := by
      nlinarith only [D,B',B'',Bb,η₀,mul_nonneg (norm_nonneg β) η₀]
    rw [norm_div,div_eq_mul_inv]
    exact (mul_le_mul S invB (inv_nonneg.mpr Jn.le) (by positivity)).trans_eq (by ring)
  exact ⟨I,Cb,E,R⟩

#print axioms actual_outer_quantitative_P_C_values_and_same_first_errors
end
end EMClassification.Tod3.SwitchedFlux