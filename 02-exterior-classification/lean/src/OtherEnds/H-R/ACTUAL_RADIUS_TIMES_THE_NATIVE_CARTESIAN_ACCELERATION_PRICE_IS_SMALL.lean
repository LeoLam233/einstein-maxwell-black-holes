import TOD6_OTHER_END_ACTUAL_UNIFORM_RADIAL_PRICE_TO_TENDSTO
import TOD6_OTHER_END_ACTUAL_TWO_ROOTS_NATIVE_TANGENT_PRESSURE_COMPARISON_R2
open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- Radial multiplication of the actual r^(-1-α) acceleration price
costs exactly one power, with a common remote threshold. -/
theorem other_end_actual_radial_times_cartesian_acceleration_price_eventually_small
    (C α ε : ℝ) (hα : 0<α) (hε : 0<ε) :
    ∃ R ≥ 1, ∀ r > R, r*(C*r^(-1-α)) < ε := by
  have hL : Tendsto (fun r : ℝ => C*r^(-α)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (_root_.tendsto_rpow_neg_atTop hα).const_mul C
  obtain ⟨b,hb⟩ := eventually_atTop.mp (hL (Iio_mem_nhds hε))
  refine ⟨max b 1,le_max_right _ _,?_⟩
  intro r hr
  have hr' : 0 < r := (show (0:ℝ)<1 by norm_num).trans ((le_max_right _ _).trans_lt hr)
  calc
    _ = C*(r^(1:ℝ)*r^(-1-α)) := by rw [Real.rpow_one]; ring
    _ = C*r^(-α) := by rw [←Real.rpow_add hr',show (1:ℝ)+(-1-α) = -α by ring]
    _ < _ := hb r ((le_max_left _ _).trans hr.le)

end
end EMClassification
#print axioms EMClassification.other_end_actual_radial_times_cartesian_acceleration_price_eventually_small
