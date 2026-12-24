import TOD2_WEDGE_TWO_NULL_SCREEN_POSITIVE_EXACT_R2
import TOD6_HORIZON_GENERATOR_PHYSICAL_INWARD_DEFINING_DERIVATIVE

open scoped RealInnerProductSpace
namespace EMClassification
noncomputable section

/-- In a Lorentz frame, the orthogonal to a nonzero null vector
cannot contain a timelike vector; no orientation sign is needed. -/
theorem horizon_corner_null_paired_with_any_timelike_ne_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k v : ℝ × E) (hk : k ≠ 0)
    (hkNull : normWedgeSplitLorentzPair k k = 0)
    (hvTime : normWedgeSplitLorentzPair v v < 0) :
    normWedgeSplitLorentzPair k v ≠ 0 := by
  have hkSq : ‖k.2‖^2 = k.1^2 := by
    rw [normWedgeSplitLorentzPair,real_inner_self_eq_norm_sq] at hkNull
    nlinarith only [hkNull]
  have hkAbs : ‖k.2‖ = |k.1| := by
    have h := abs_nonneg k.1
    have h' := norm_nonneg k.2
    rw [←sq_abs k.1] at hkSq
    nlinarith only [hkSq,h,h']
  have hvAbs : ‖v.2‖ < |v.1| := by
    rw [normWedgeSplitLorentzPair,real_inner_self_eq_norm_sq] at hvTime
    have h : ‖v.2‖^2 < |v.1|^2 := by rw [sq_abs]; nlinarith only [hvTime]
    nlinarith only [h, abs_nonneg v.1,norm_nonneg v.2]
  have hkPos : 0 < |k.1| := by
    by_contra! h
    have h0 := le_antisymm h (abs_nonneg k.1)
    have h00 : k.1 = 0 := abs_eq_zero.mp h0
    have h000 : k.2 = 0 := norm_eq_zero.mp (hkAbs.trans h0)
    exact hk (Prod.ext h00 h000)
  intro H
  have HI : inner ℝ k.2 v.2 = k.1*v.1 := by
    rw [normWedgeSplitLorentzPair] at H
    linarith only [H]
  have Hbound : |inner ℝ k.2 v.2| ≤ ‖k.2‖*‖v.2‖ := by
    apply abs_le.mpr
    refine ⟨?_,real_inner_le_norm _ _⟩
    have Hneg := real_inner_le_norm (-k.2) v.2
    rw [inner_neg_left,norm_neg] at Hneg
    exact neg_le.mp Hneg
  rw [HI,abs_mul,hkAbs] at Hbound
  exact (not_le_of_gt (mul_lt_mul_of_pos_left hvAbs hkPos)) Hbound

/-- With the original metric and defining gradient written in any exact
Lorentz frame, the physical old defining function has nonzero derivative
along a new timelike vertical. -/
theorem horizon_corner_defining_derivative_transverse_in_original_metric
    {G : Cov2} {z : SpaceTimeModel} (f : SpaceTimeModel → ℝ)
    (v : SpaceTimeModel)
    (e : SpaceTimeModel ≃L[ℝ] (ℝ × SpaceModel))
    (hMetric : ∀ u w, chartB G z u w = normWedgeSplitLorentzPair (e u) (e w))
    (hDet : IsUnit (G z).det)
    (hNull : chartB G z (chartGradient G f z) (chartGradient G f z) = 0)
    (hReg : fderiv ℝ f z ≠ 0)
    (hTime : chartB G z v v < 0) :
    fderiv ℝ f z v ≠ 0 := by
  let k := chartGradient G f z
  have hk : e k ≠ 0 := by
    intro he
    have h0 : k = 0 := e.injective (he.trans e.map_zero.symm)
    apply hReg
    ext w
    change fderiv ℝ f z w = 0
    rw [←chartGradient_pair G f z w hDet]
    change chartB G z w k = 0
    rw [h0,map_zero]
  have hPair := horizon_corner_null_paired_with_any_timelike_ne_zero (e k) (e v) hk
    (by rw [←hMetric]; exact hNull) (by rw [←hMetric]; exact hTime)
  rw [←hMetric] at hPair
  have hcomm : chartB G z k v = chartB G z v k := by
    rw [hMetric,hMetric,normWedgeSplitLorentzPair,normWedgeSplitLorentzPair,real_inner_comm (e k).2 (e v).2]
    ring
  rwa [hcomm,chartGradient_pair G f z v hDet] at hPair

end
end EMClassification
#print axioms EMClassification.horizon_corner_null_paired_with_any_timelike_ne_zero
#print axioms EMClassification.horizon_corner_defining_derivative_transverse_in_original_metric
