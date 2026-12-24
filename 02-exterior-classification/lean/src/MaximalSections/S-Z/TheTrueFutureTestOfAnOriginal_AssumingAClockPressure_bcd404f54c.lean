import C30RTod5TheTrueComparisonObserverKeepsEveryControlledOriginalRimAngleR3

namespace EMClassification.Tod4
open Set Function ContinuousLinearMap
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- Testing the actual differential on the entire genuine future
cone proves strict negativity of its dual square. The witness of
failure would be one explicitly constructed future null vector. -/
theorem c30rTod5_the_same_bilinear_future_cone_test_forces_the_actual_clock_dual_to_have_strictly_negative_square
    {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V]
    (g:V→L[ℝ]V→L[ℝ]ℝ)(sym:∀x y,g x y=g y x)
    (T W:V)(timelike:g T T<0)
    (positive:∀v:V,g v v≤0→g v T<0→0<g W v):
    g W W<0:=by
  by_contra! bad
  let r:ℝ:= -g T T
  let a:ℝ:=g W T
  have rp:0<r:=neg_pos.mpr timelike
  have ap:0<a:=positive T timelike.le timelike
  let Z:V:=W+(a/r) • T
  have tt:g T T= -r:=by dsimp only [r];ring
  have az:g W T=a:=rfl
  have orth:g Z T=0:=by
    dsimp only [Z]
    simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
    rw [az,tt]
    field_simp [rp.ne']
    ring
  let d:=g Z Z
  have wz:g W Z=d:=by
    calc
      _=g Z W:=sym _ _
      _=g Z (Z-(a/r) • T):=by rw [show Z-(a/r) • T=W by dsimp only [Z];abel]
      _=d:=by rw [map_sub,map_smul,smul_eq_mul,orth,mul_zero,sub_zero]
  have dd:d=g W W+a^2/r:=by
    rw [←wz]
    dsimp only [Z]
    rw [map_add,map_smul,smul_eq_mul,az]
    ring
  have dp:0<d:=by rw [dd];exact add_pos_of_nonneg_of_pos bad (div_pos (sq_pos_of_pos ap) rp)
  let h:=Real.sqrt (r/d)
  have hp:0<h:=Real.sqrt_pos.mpr (div_pos rp dp)
  have hs:h^2=r/d:=Real.sq_sqrt (div_nonneg rp.le dp.le)
  let V₀:=T-h • Z
  have f:g V₀ T=g T T:=by
    dsimp only [V₀]
    simp only [map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,smul_eq_mul,orth,mul_zero,sub_zero]
  have eq:g V₀ V₀=0:=by
    have opp:g T Z=0:=(sym T Z).trans orth
    change g (T-h • Z) (T-h • Z)=0
    simp only [map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,smul_eq_mul,orth,opp,tt,mul_zero,sub_zero,show g Z Z=d from rfl]
    have s:h*h*d=r:=by rw [←pow_two,hs,div_mul_cancel₀ _ dp.ne']
    nlinarith only [s]
  have hd:a≤h*d:=by
    have hD:(h*d)^2=r*d:=by rw [mul_pow,hs];field_simp [dp.ne'] <;> ring
    have H:r*d≥a^2:=by
      rw [dd,mul_add,show r*(a^2/r)=a^2 by field_simp [rp.ne']]
      exact le_add_of_nonneg_left (mul_nonneg rp.le bad)
    by_contra! H'
    have p₀:0<(a-h*d)*(a+h*d):=mul_pos (sub_pos.mpr H') (add_pos_of_pos_of_nonneg ap (mul_nonneg hp.le dp.le))
    nlinarith only [hD,H,p₀]
  have final:=positive V₀ eq.le (by rw [f];exact timelike)
  change 0<g W (T-h • Z) at final
  rw [map_sub,map_smul,smul_eq_mul,az,wz] at final
  exact (not_lt_of_ge hd) (sub_pos.mp final)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_bilinear_future_cone_test_forces_the_actual_clock_dual_to_have_strictly_negative_square
