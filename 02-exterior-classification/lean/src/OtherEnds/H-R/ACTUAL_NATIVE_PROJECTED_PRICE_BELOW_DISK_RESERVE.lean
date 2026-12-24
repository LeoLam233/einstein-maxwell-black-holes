import TOD6_OTHER_END_ACTUAL_UNIFORM_RADIAL_PRICE_TO_TENDSTO
import TOD6_OTHER_END_ACTUAL_TWO_ROOTS_NATIVE_TANGENT_PRESSURE_COMPARISON_R2
open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- One radius makes the exact tilted, tangent and projected pressure
price strictly smaller than the prescribed fixed disk reserve. -/
theorem other_end_actual_native_projected_first_price_eventually_below_reserve
    (a C P : ℝ) (ha : 0 < a) (hP : 0 < P) :
    ∃ R : ℝ, ∀ x : SpaceModel, R < ‖x‖ → C*‖x‖^(-1-a) < P := by
  have ha' : 0 < 1+a := by linarith
  have hL : Tendsto (fun r : ℝ => C*r^(-1-a)) atTop (𝓝 0) := by
    simpa only [mul_zero, show -(1+a) = -1-a by ring] using
      (_root_.tendsto_rpow_neg_atTop ha').const_mul C
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hL (Iio_mem_nhds hP))
  exact ⟨R,fun x hx => hR ‖x‖ hx.le⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_native_projected_first_price_eventually_below_reserve
