import TOD6_HORIZON_GENERATOR_CANONICAL_TUBE_PARAMETER_COLUMNS_R2
import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_FOUR_COLUMN_UNIT_SPHERE_JACOBIAN_MARGIN_IS_THE_SAME_LOWER_OPERATOR_PRICE_ON_ALL_DISPLACEMENTS_AND_IMPLIES_GENUINE_CHART_INJECTIVITY
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def originalNativeScreenInsertion:(ℝ×ℝ)→L[ℝ]OriginalGeneratorTubeParameters:=
  (0:(ℝ×ℝ)→L[ℝ]ℝ).prod ((ContinuousLinearMap.id ℝ (ℝ×ℝ)).prod (0:(ℝ×ℝ)→L[ℝ]ℝ))

theorem actual_original_linear_screen_scalar_splits_into_its_own_two_genuine_axis_readings (f:(ℝ×ℝ)→L[ℝ]ℝ) (u:ℝ×ℝ):
    f u=u.1*f (1,0)+u.2*f (0,1):=by
  have he:u=u.1 • ((1,0):ℝ×ℝ)+u.2 • ((0,1):ℝ×ℝ):=by ext <;> simp
  simpa only [map_add,map_smul,smul_eq_mul] using congrArg f he

theorem actual_original_linear_screen_scalar_with_two_genuine_height_prices_has_one_operator_bound_for_every_screen_direction
    (f:(ℝ×ℝ)→L[ℝ]ℝ) (r C₁ C₂:ℝ)
    (hX:|f (1,0)|≤C₁*r) (hY:|f (0,1)|≤C₂*r) (u:ℝ×ℝ):
    |f u|≤(C₁+C₂)*(r*‖u‖):=by
  have hA:|u.1|≤‖u‖:=by simpa only [Prod.norm_def,Real.norm_eq_abs] using (le_max_left |u.1| |u.2|)
  have hB:|u.2|≤‖u‖:=by simpa only [Prod.norm_def,Real.norm_eq_abs] using (le_max_right |u.1| |u.2|)
  calc
    |f u|=|u.1*f (1,0)+u.2*f (0,1)|:=congrArg abs (actual_original_linear_screen_scalar_splits_into_its_own_two_genuine_axis_readings f u)
    _≤|u.1*f (1,0)| + |u.2*f (0,1)|:=abs_add_le _ _
    _=|u.1| * |f (1,0)| + |u.2| * |f (0,1)|:=by rw [abs_mul,abs_mul]
    _≤‖u‖*(C₁*r)+‖u‖*(C₂*r):=add_le_add (mul_le_mul hA hX (abs_nonneg _) (norm_nonneg _)) (mul_le_mul hB hY (abs_nonneg _) (norm_nonneg _))
    _=(C₁+C₂)*(r*‖u‖):=by ring
end
end EMClassification
#print axioms EMClassification.actual_original_linear_screen_scalar_with_two_genuine_height_prices_has_one_operator_bound_for_every_screen_direction
