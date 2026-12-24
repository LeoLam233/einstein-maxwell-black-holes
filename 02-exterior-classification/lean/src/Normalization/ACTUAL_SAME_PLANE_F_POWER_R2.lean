import TOD2_NORM_TRUE_HEIGHT_PHYSICAL_RADIUS_PRICES_R3

/-! Transfer the true positive-lapse improvement to the very
same actual planar weight P²=∫ f R^(-2-δ), with one constant
independent of the graph height. -/
namespace EMClassification.RadialLiftIVP
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4450
set_option maxHeartbeats 2600000

theorem norm_actual_same_radius_f_source_prices
    (r R f g C K δ : ℝ) (R0 : 0<R) (compare : R/2≤r)
    (f0 : 0<f) (C0 : 0≤C) (K0 : 0≤K) (δ0 : 0<δ)
    (fBound : f≤C*r^(-δ:ℝ))
    (gBound : |g|≤K*r^(-1-δ/2:ℝ)*Real.sqrt f) :
    let P := R^(-1-δ/2:ℝ)*Real.sqrt f
    f/R≤Real.sqrt (C*2^δ)*P ∧ |g|≤(K*2^(1+δ/2:ℝ))*P := by
  intro P
  have b := norm_physical_height_power_transfer R r δ R0 compare δ0.le
  have up : f≤(C*2^δ)*R^(-δ:ℝ) :=
    (fBound.trans (mul_le_mul_of_nonneg_left b C0)).trans_eq (by ring)
  have weight : Real.sqrt (R^(-δ:ℝ))/R=R^(-1-δ/2:ℝ) := by
    have Rinv : R⁻¹=R^(-1:ℝ) := by rw [Real.rpow_neg R0.le,Real.rpow_one]
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul R0.le,div_eq_mul_inv,Rinv,←Real.rpow_add R0]
    congr 1
    ring
  have sf : Real.sqrt f≤Real.sqrt (C*2^δ)*Real.sqrt (R^(-δ:ℝ)) := by
    refine (Real.sqrt_le_sqrt up).trans_eq ?_
    exact Real.sqrt_mul (mul_nonneg C0 (Real.rpow_nonneg (by norm_num) _)) _
  have eq : f/R=Real.sqrt f*(Real.sqrt f/R) := by
    rw [←mul_div_assoc,←sq,Real.sq_sqrt f0.le]
  constructor
  · rw [eq]
    have q := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right sf R0.le) (Real.sqrt_nonneg f)
    refine q.trans_eq ?_
    unfold P
    rw [mul_div_assoc,weight]
    ring
  · have r := norm_physical_height_power_transfer R r (1+δ/2) R0 compare (by linarith only [δ0])
    have ex : -(1+δ/2)= -1-δ/2 := by ring
    rw [ex] at r
    exact (gBound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r K0)
      (Real.sqrt_nonneg _))).trans_eq (by unfold P;ring)

end
end EMClassification.RadialLiftIVP
#print axioms EMClassification.RadialLiftIVP.norm_actual_same_radius_f_source_prices
