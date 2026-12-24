import TOD4_TOD5_S1_ACTUAL_THE_FIRST_COPIED_PHYSICAL_WIDTH_AND_REAL_ARTIFICIAL_RIM_PAY_THE_SECOND_SIGNED_CLOCK
import TOD4_S1_ACTUAL_TEMPORAL_LOCAL_CLOCK_ON_UNIT_CAUSAL

open Set Filter Function Topology Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 3300000 in
/-- The signed second clock first controls auxiliary-unit
physical vectors in its own native chart. The exact
differential of the same temporal product transfers that
bound to every original future direction of the height
room. No reparametrization of the original vertical or
independent nearby time derivative is substituted. -/
theorem actualS1_the_same_signed_second_clock_pays_a_true_native_product_conormal_price
    (F : (ℝ×E)→SpaceTimeModel) (q : ℝ×E) (τ : SpaceTimeModel→ℝ)
    (FD : DifferentiableAt ℝ F q) (τD : DifferentiableAt ℝ τ (F q))
    (g A : SpaceTimeModel→L[ℝ]SpaceTimeModel→L[ℝ]ℝ) (W : SpaceTimeModel)
    (c b : ℝ) (c₀ : 0<c) (b₀ : 0<b)
    (aux : ∀ v,c*‖v‖^2≤A v v)
    (margin : ∀ u,A u u=1→g u u≤0→g u W≤0→(1/2:ℝ)≤fderiv ℝ τ (F q) u) :
    let J := fderiv ℝ F q
    (∀ v,b*‖v‖≤‖J v‖)→
    ∀ v,g (J v) (J v)≤0→g (J v) W≤0→
      (Real.sqrt c*b/2)*‖v‖≤fderiv ℝ (τ∘F) q v := by
  intro J lower v causal future
  have chain : HasFDerivAt (τ∘F) ((fderiv ℝ τ (F q)).comp J) q :=
    τD.hasFDerivAt.comp q FD.hasFDerivAt
  rw [chain.fderiv,ContinuousLinearMap.comp_apply]
  by_cases V : v=0
  · rw [V,map_zero,map_zero,norm_zero,mul_zero]
  let w := J v
  have wn : 0<‖w‖ := (mul_pos b₀ (norm_pos_iff.mpr V)).trans_le (lower v)
  have ap : 0<A w w := (mul_pos c₀ (sq_pos_of_pos wn)).trans_le (aux w)
  let r := Real.sqrt (A w w)
  have r₀ : 0<r := Real.sqrt_pos.mpr ap
  have rr : r^2=A w w := Real.sq_sqrt ap.le
  let u := r⁻¹ • w
  have n : A u u=1 := by
    calc
      A u u=(r⁻¹*r⁻¹)*(A w w) := by
        simp only [u,map_smul,_root_.smul_apply,smul_eq_mul]
        ring
      _=1 := by rw [←rr]; field_simp [r₀.ne']
  have uc : g u u≤0 := by
    simp only [u,map_smul,_root_.smul_apply,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr r₀.le)
      (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr r₀.le) causal)
  have uf : g u W≤0 := by
    simp only [u,map_smul,_root_.smul_apply,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr r₀.le) future
  have D := margin u n uc uf
  have scale : r/2≤fderiv ℝ τ (F q) w := by
    have H := mul_le_mul_of_nonneg_left D r₀.le
    rw [show fderiv ℝ τ (F q) u=r⁻¹*fderiv ℝ τ (F q) w by
      simp only [u,map_smul,smul_eq_mul],←mul_assoc,mul_inv_cancel₀ r₀.ne',one_mul] at H
    exact (by linarith only [H])
  have sqrtPrice : Real.sqrt c*‖w‖≤r := by
    apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) wn.le) r₀.le).mp
    rw [mul_pow,Real.sq_sqrt c₀.le,rr]
    exact aux w
  calc
    (Real.sqrt c*b/2)*‖v‖=(Real.sqrt c*(b*‖v‖))/2 := by ring
    _≤(Real.sqrt c*‖w‖)/2 := by gcongr; exact lower v
    _≤r/2 := div_le_div_of_nonneg_right sqrtPrice (by norm_num)
    _≤fderiv ℝ τ (F q) (J v) := scale

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_the_same_signed_second_clock_pays_a_true_native_product_conormal_price
