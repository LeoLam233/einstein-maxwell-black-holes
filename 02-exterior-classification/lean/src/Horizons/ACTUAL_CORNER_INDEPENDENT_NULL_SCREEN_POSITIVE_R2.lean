import TOD2_WEDGE_TWO_NULL_SCREEN_POSITIVE_EXACT_R2

open Function
open scoped RealInnerProductSpace
namespace EMClassification
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Same two actual independent null lines, with no separate time
orientation prerequisite: divide their nonzero written time slots
to normalize both to 1 before invoking the true positive screen. -/
theorem horizon_corner_independent_null_common_screen
    (u v : ℝ × E) (hu : u ≠ 0) (hv : v ≠ 0)
    (huN : normWedgeSplitLorentzPair u u = 0) (hvN : normWedgeSplitLorentzPair v v = 0)
    (hsep : ∀ c : ℝ, v ≠ c • u)
    (w : ℝ × E) (hw : w ≠ 0)
    (hwu : normWedgeSplitLorentzPair u w = 0) (hwv : normWedgeSplitLorentzPair v w = 0) :
    0 < normWedgeSplitLorentzPair w w := by
  have hScal (c : ℝ) (r s : ℝ × E) :
      normWedgeSplitLorentzPair (c • r) s = c*normWedgeSplitLorentzPair r s := by
    simp only [normWedgeSplitLorentzPair,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      real_inner_smul_left]
    ring
  have hSwap (r s : ℝ × E) :
      normWedgeSplitLorentzPair r s = normWedgeSplitLorentzPair s r := by
    unfold normWedgeSplitLorentzPair
    rw [real_inner_comm r.2 s.2]
    ring
  have hTime (r : ℝ × E) (hr : r ≠ 0) (hN : normWedgeSplitLorentzPair r r = 0) :
      r.1 ≠ 0 := by
    intro h
    unfold normWedgeSplitLorentzPair at hN
    rw [h,neg_zero,zero_mul,zero_add,real_inner_self_eq_norm_sq] at hN
    have hn : ‖r.2‖ = 0 := by nlinarith only [hN]
    exact hr (Prod.ext h (norm_eq_zero.mp hn))
  let U := u.1⁻¹ • u
  let V := v.1⁻¹ • v
  have hu0 := hTime u hu huN
  have hv0 := hTime v hv hvN
  have hU₀ : U.1 = 1 := inv_mul_cancel₀ hu0
  have hV₀ : V.1 = 1 := inv_mul_cancel₀ hv0
  have hUnit (r : ℝ × E) (h₀ : r.1 = 1) (hN : normWedgeSplitLorentzPair r r = 0) :
      ‖r.2‖ = r.1 := by
    unfold normWedgeSplitLorentzPair at hN
    rw [h₀,real_inner_self_eq_norm_sq] at hN
    rw [h₀]
    nlinarith only [hN,norm_nonneg r.2]
  have hUN : normWedgeSplitLorentzPair U U = 0 := by
    change normWedgeSplitLorentzPair (u.1⁻¹ • u) (u.1⁻¹ • u) = 0
    rw [hScal,hSwap u _,hScal,huN,mul_zero,mul_zero]
  have hVN : normWedgeSplitLorentzPair V V = 0 := by
    change normWedgeSplitLorentzPair (v.1⁻¹ • v) (v.1⁻¹ • v) = 0
    rw [hScal,hSwap v _,hScal,hvN,mul_zero,mul_zero]
  have hSep : U.1⁻¹ • U.2 ≠ V.1⁻¹ • V.2 := by
    intro h
    rw [hU₀,hV₀,inv_one,one_smul,one_smul] at h
    have hEq : U=V := Prod.ext (hU₀.trans hV₀.symm) h
    apply hsep (v.1*u.1⁻¹)
    rw [←smul_smul]
    change v = v.1 • U
    rw [hEq]
    change v = v.1 • (v.1⁻¹ • v)
    rw [smul_smul,mul_inv_cancel₀ hv0,one_smul]
  have hUw : normWedgeSplitLorentzPair U w = 0 := by dsimp only [U]; rw [hScal,hwu,mul_zero]
  have hVw : normWedgeSplitLorentzPair V w = 0 := by dsimp only [V]; rw [hScal,hwv,mul_zero]
  exact (norm_wedge_distinct_future_null_and_common_screen U V
    (hU₀.symm ▸ zero_lt_one) (hV₀.symm ▸ zero_lt_one) (hUnit U hU₀ hUN)
    (hUnit V hV₀ hVN) hSep).2 w hw hUw hVw

end
end EMClassification
#print axioms EMClassification.horizon_corner_independent_null_common_screen
