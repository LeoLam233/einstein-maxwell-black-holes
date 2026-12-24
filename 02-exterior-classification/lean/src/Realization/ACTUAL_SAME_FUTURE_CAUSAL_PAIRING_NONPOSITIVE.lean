import TOD2_REALIZATION_ACTUAL_INTERPOLATED_NATIVE_OBSERVERS_SAME_FUTURE_R2

/-! Two genuine future causal columns for the same original
timelike observer have nonpositive pairing. The proof uses a
positive timelike perturbation of one column, never changes the
form or its orientation. -/
namespace EMClassification.ConverseGlue
open Set Function
open scoped Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
local notation "E" => SpaceTimeModel

theorem actual_same_Lorentz_future_causal_pairing_is_nonpositive
    (B:E→L[ℝ]E→L[ℝ]ℝ) (A:E≃L[ℝ]E)
    (R:∀u v,B u v= -(A u 0*A v 0)+∑j:Ix3,A u j.succ*A v j.succ)
    (o u w:E) (O:B o o<0) (U:B u u≤0) (Ut:B u o<0) (W:B w w≤0) (Wt:B w o<0) :
    B u w≤0 := by
  have symm (a b:E):B a b=B b a:=by rw [R,R];simp only [mul_comm]
  have u0:u≠0 := by
    intro e
    rw [e,map_zero] at Ut
    exact (lt_irrefl (0:ℝ)) Ut
  by_contra! q
  let e:=B u w/(-(2*B u o))
  have den : 0< -(2*B u o) := neg_pos.mpr (mul_neg_of_pos_of_neg (by norm_num) Ut)
  have e0 : 0<e:=div_pos q den
  let z:=w+e • o
  have z0 : B z z<0 := by
    have F : B z z=B w w+2*e*B w o+e^2*B o o := by
      simp only [z,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,symm o w]
      ring
    rw [F]
    have zw : 2*e*B w o<0 := mul_neg_of_pos_of_neg (mul_pos (by norm_num) e0) Wt
    exact add_neg_of_neg_of_nonpos (add_neg_of_nonpos_of_neg W zw)
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) O.le)
  have oz : B z o<0 := by
    simp only [z,map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
    exact add_neg Wt (mul_neg_of_pos_of_neg e0 O)
  have I := (actual_lorentz_same_future_observers_can_be_interpolated B A R o z O z0 oz
    1 zero_le_one le_rfl).2 u u0 U
  have K : B u z<0 := by
    simp only [sub_self,zero_smul,one_smul,zero_add] at I
    exact I.mpr Ut
  have Eprod : e*(-(2*B u o))=B u w:=div_mul_cancel₀ _ den.ne'
  have Kexp : B u z=B u w+e*B u o := by simp [z,smul_eq_mul]
  rw [Kexp] at K
  nlinarith only [Eprod,K,q]

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_same_Lorentz_future_causal_pairing_is_nonpositive
