import TOD2_NORM_ACTUAL_DB_CURL_POINTWISE_PRICE_R9
import TOD2_NORM_ACTUAL_PLANAR_A_BUDGET_FROM_SAME_CURL_R3

/-! Exact coefficient at the receiver of the original db
estimate: the A_w error has R^(-δ) times A/R, whereas the
same lapse rows are controlled by the positive P carrier. -/
namespace EMClassification
open Set Filter Function MeasureTheory
noncomputable section
set_option maxRecDepth 4450
set_option maxHeartbeats 3850000

theorem norm_true_planar_curl_price_after_same_lapse_rows
    (D G f p curl R K δ:ℝ) (A U:NormPlane)
    (r0:0<R) (k:1≤K) (f0:0≤f) (p0:0≤p)
    (gp:|G|≤K*p) (up:‖U‖≤K*p) (fp:f/R≤K*p)
    (raw:|curl|≤96*|D|+64*K*(|U.1|+|U.2|+2*K*|G|+|f|/R)+
      K*R^(-1-δ:ℝ)*(|A.1|+|A.2|)) :
    let C := 96+64*K^2*(3+2*K)+2*K
    |curl|≤C*(|D|+|p|)+C*R^(-δ:ℝ)*(‖A‖/R) := by
  intro C
  have k0 : 0≤K := zero_le_one.trans k
  have a1 (x:NormPlane) : |x.1|≤‖x‖ := by rw [Prod.norm_def,←Real.norm_eq_abs];exact le_max_left _ _
  have a2 (x:NormPlane) : |x.2|≤‖x‖ := by rw [Prod.norm_def,←Real.norm_eq_abs];exact le_max_right _ _
  have pu : |U.1|+|U.2|+2*K*|G|+|f|/R≤K*(3+2*K)*p := by
    rw [abs_of_nonneg f0]
    have q := mul_le_mul_of_nonneg_left gp (by positivity : 0≤2*K)
    linarith only [(a1 U).trans up,(a2 U).trans up,q,fp]
  have pa : |A.1|+|A.2|≤2*‖A‖ := by linarith only [a1 A,a2 A]
  have T₁ := mul_le_mul_of_nonneg_left pu (by positivity : 0≤64*K)
  have T₂ := mul_le_mul_of_nonneg_left pa (by positivity : 0≤K*R^(-1-δ:ℝ))
  have b : K*R^(-1-δ:ℝ)*(2*‖A‖)=2*K*R^(-δ:ℝ)*(‖A‖/R) := by
    rw [div_eq_mul_inv,←Real.rpow_neg_one]
    have e : R^(-1-δ:ℝ)=R^(-δ:ℝ)*R^(-1:ℝ) := by
      rw [←Real.rpow_add r0];congr 1;ring
    rw [e]
    ring
  rw [b] at T₂
  have b₀ : 0≤64*K^2*(3+2*K) := by positivity
  have g₁ : 96≤C := by unfold C;linarith only [b₀,k0]
  have g₂ : 64*K^2*(3+2*K)≤C := by unfold C;linarith only [k0]
  have g₃ : 2*K≤C := by unfold C;linarith only [show 0≤64*K^2*(3+2*K) by positivity]
  have d := mul_le_mul_of_nonneg_right g₁ (abs_nonneg D)
  have pp := mul_le_mul_of_nonneg_right g₂ p0
  have a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right g₃ (Real.rpow_nonneg r0.le (-δ:ℝ)))
    (div_nonneg (norm_nonneg A) r0.le)
  rw [abs_of_nonneg p0]
  nlinarith only [raw,T₁,T₂,d,pp,a]

end
end EMClassification
#print axioms EMClassification.norm_true_planar_curl_price_after_same_lapse_rows
