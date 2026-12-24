import TOD6_OTHER_END_ACTUAL_SCALAR_SLOTS_TANGENT_HESSIAN_NORMAL_PRICE_R5
import TOD2_NORM_KOSZUL_VECTOR_PRICES
open Set Filter Function
open scoped Topology Matrix ContDiff
namespace EMClassification
noncomputable section

/-- The two exact corner laws imply a joint AF price in Cartesian
coordinates. The denominator |v+w|² is at least one; no reciprocal
power of the small difference |v-w| occurs. -/
theorem other_end_actual_both_exact_corner_laws_have_uniform_cartesian_price
    (h K : SpatialCov2) (x v w u a : SpaceModel) (q D : ℝ)
    (hD : 0 ≤ D) (hI : ∀ i j, |(h x)⁻¹ i j| ≤ 2)
    (hK : ∀ i j, |K x i j| ≤ D) (hDg : ∀ i j, ‖fderiv ℝ (fun y => h y i j) x‖ ≤ D)
    (hv : ‖v‖≤2) (hw : ‖w‖≤2) (hu : ‖u‖≤2)
    (hq : 1≤q) (ha : a + normCutIntrinsicGamma h x u u = (2*endMatrixPair (K x) u u/q) • (v+w)) :
    ‖a‖ ≤ 1300*D ∧ |endMatrixPair (K x) u (v+w)/2| ≤ 36*D := by
  have hs : ‖v+w‖≤4 := (norm_add_le _ _).trans (by linarith only [hv,hw])
  have hKr (z : SpaceModel) (L : ℝ) (hL : ‖z‖ ≤ L) :
      |endMatrixPair (K x) u z| ≤ (9*D*2)*L := by
    exact (endMatrixPair_bound hK u z).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hu (by positivity)) hL (norm_nonneg _) (by positivity))
  have hKu : |endMatrixPair (K x) u u| ≤ 36*D := (hKr u 2 hu).trans_eq (by ring)
  have hKs : |endMatrixPair (K x) u (v+w)| ≤ 72*D := (hKr (v+w) 4 hs).trans_eq (by ring)
  have hqP : 0<q := by linarith only [hq]
  have hCoef : |2*endMatrixPair (K x) u u/q| ≤ 72*D := by
    rw [abs_div,abs_of_pos hqP,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ hqP]
    calc
      _ ≤ 2*(36*D) := by linarith only [hKu]
      _ = (72*D)*1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hq (by positivity)
  have hCov : ‖a+normCutIntrinsicGamma h x u u‖ ≤ 288*D := by
    rw [ha,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul hCoef hs (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hΓ := norm_original_gamma_tangent_vector_price h x u u 2 D (by norm_num) hI hDg
  have hΓ' : ‖normCutIntrinsicGamma h x u u‖ ≤ 972*D := by
    apply hΓ.trans
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity)) hu (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hCart : ‖a‖ ≤ ‖a+normCutIntrinsicGamma h x u u‖+‖normCutIntrinsicGamma h x u u‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (a+normCutIntrinsicGamma h x u u) (normCutIntrinsicGamma h x u u)
  refine ⟨by linarith only [hCart,hCov,hΓ',hD],?_⟩
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hKs]

end
end EMClassification
#print axioms EMClassification.other_end_actual_both_exact_corner_laws_have_uniform_cartesian_price
