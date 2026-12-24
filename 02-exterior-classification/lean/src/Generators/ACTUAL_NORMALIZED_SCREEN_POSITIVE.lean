import TOD6_HORIZON_GENERATOR_NULL_TRANSVERSE_PAST

namespace EMClassification
noncomputable section

theorem LightScreen.actual_normalized_complement_positive
    {B : ChartBilinear} {k X Y w : SpaceTimeModel} (h : LightScreen B k X Y)
    (hs : ∀ u v, B u v = B v u) (hk : B k k = 0)
    {t : SpaceTimeModel} (ht : B k t ≠ 0)
    (lam : SpaceTimeModel →L[ℝ] ℝ) (hLam : lam k = 1)
    (hw : B k w = 0) (hLw : lam w = 0) (hwne : w ≠ 0) :
    0 < B w w := by
  obtain ⟨N,hN,hNX,hNY⟩ := h.transverse hs ht
  have hd := h.decompose hs hk hN hNX hNY w hw
  have hnn := h.orthogonal_square_nonnegative hs hk hN hNX hNY hw
  by_contra! hn
  have hz := le_antisymm hn hnn
  have hh := congrArg (fun v => B v w) hd
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hz,hw,mul_zero,zero_add] at hh
  have hX : B X w = 0 := by
    by_contra hX'
    nlinarith only [hh,sq_pos_of_ne_zero hX',sq_nonneg (B Y w)]
  have hY : B Y w = 0 := by
    by_contra hY'
    nlinarith only [hh,sq_nonneg (B X w),sq_pos_of_ne_zero hY']
  have hr : w = B N w • k := by
    simpa only [hX,hY,zero_smul,add_zero] using hd
  have hcoef := congrArg lam hr
  rw [hLw,map_smul,smul_eq_mul,hLam,mul_one] at hcoef
  exact hwne (by rw [hr,← hcoef,zero_smul])

end
end EMClassification
#print axioms EMClassification.LightScreen.actual_normalized_complement_positive