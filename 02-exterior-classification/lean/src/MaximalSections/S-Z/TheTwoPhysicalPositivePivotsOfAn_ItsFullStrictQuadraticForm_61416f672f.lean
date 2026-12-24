import C30RTod5TheActualTwoDimensionalPositiveScreenPaysItsSmoothOriginalWeakEnergyFactorAndLiteralWeightedDriftPairing

namespace EMClassification.Tod4
noncomputable section
set_option autoImplicit false

theorem c30rTod5_the_same_positive_first_screen_slot_and_determinant_make_its_two_dimensional_quadratic_strict
    (a b c:ℝ)(ap:0<a)(dp:0<a*c-b^2)(v:ℝ×ℝ)(vn:v≠0) :
    0<c30rTod5ActualScreenDualPair a b c v v := by
  have p:0<c-b^2/a:=by
    have e:(a*c-b^2)/a=c-b^2/a:=by field_simp [ap.ne']
    exact e ▸ div_pos dp ap
  have id:c30rTod5ActualScreenDualPair a b c v v=
      a*(v.1+(b/a)*v.2)^2+(c-b^2/a)*v.2^2:=by
    unfold c30rTod5ActualScreenDualPair
    field_simp [ap.ne'] <;> ring
  rw [id]
  by_cases h:v.2=0
  · have h₁:v.1≠0:=fun f=>vn (Prod.ext f h)
    simpa [h] using mul_pos ap (sq_pos_of_ne_zero h₁)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ap.le (sq_nonneg _)) (mul_pos p (sq_pos_of_ne_zero h))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_positive_first_screen_slot_and_determinant_make_its_two_dimensional_quadratic_strict