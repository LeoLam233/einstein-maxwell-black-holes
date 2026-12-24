import TOD6_HORIZON_GENERATOR_NULL_TRANSVERSE_PAST
import TOD6_HORIZON_GENERATOR_NULL_TRANSVERSE_NONORTHOGONAL_R2

open Set Function
namespace EMClassification
noncomputable section

/-- Equality in the null orthogonal-plane cone estimate forces
the direction into the same null line. Its orientation fixes the
coefficient to be strictly positive. -/
theorem LightScreen.future_causal_null_perp_positive_line
    {B : ChartBilinear} {k X Y N w T : SpaceTimeModel}
    (h : LightScreen B k X Y)
    (hs : ∀ u v, B u v = B v u) (hNull : B k k = 0)
    (hN : B k N = 1) (hNX : B X N = 0) (hNY : B Y N = 0)
    (hw : B k w = 0) (hC : B w w ≤ 0)
    (hkt : B k T < 0) (hwt : B w T < 0) :
    ∃ α : ℝ, 0 < α ∧ w = α • k := by
  have hd := h.decompose hs hNull hN hNX hNY w hw
  have he : B w w = (B X w)^2 + (B Y w)^2 := by
    rw [congrArg (fun v => B v w) hd]
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hw,mul_zero,zero_add,pow_two]
  rw [he] at hC
  have hx : B X w = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith only [hC,sq_nonneg (B Y w)]) (sq_nonneg _))
  have hy : B Y w = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith only [hC,sq_nonneg (B X w)]) (sq_nonneg _))
  have hw' : w = B N w • k := by simpa only [hx,hy,zero_smul,add_zero,zero_add] using hd
  have hT : (B N w)*(B k T) < 0 :=
    calc
      (B N w)*(B k T) = B (B N w • k) T := by simp only [map_smul,smul_apply,smul_eq_mul]
      _ = B w T := congrArg (fun u => B u T) hw'.symm
      _ < 0 := hwt
  have hPos : 0 < B N w := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hn hkt.le)) hT
  exact ⟨B N w,hPos,hw'⟩

end
end EMClassification
#print axioms EMClassification.LightScreen.future_causal_null_perp_positive_line
