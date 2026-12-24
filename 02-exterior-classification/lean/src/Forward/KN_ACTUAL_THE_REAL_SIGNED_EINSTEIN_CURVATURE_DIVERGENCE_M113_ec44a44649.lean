import TOD2_FORWARD_KN_ACTUAL_THE_COMPLETE_NONSTATIC_GAUSS_LAW_ON_THE_ONE_PHYSICAL_NORMAL_CHART_ALSO_KEEPS_THE_ACTUAL_COORDINATE_MAP_SMOOTH_INVERSE_F_H88D7A26C1E_M112
import TOD2_FORWARD_KN_ACTUAL_ONE_GENUINE_ERNST_SOURCE_AND_ITS_SPACELIKE_ORIGINAL_SECTION_AUTOMATICALLY_GENERATE_BOTH_THE_UNIT_NORMAL_AND_THE_CURL_IN_THE_SAME_ORIENTED_GAUSS_COORDINATES_M107
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_NONSTATIC_ELECTROVAC_GAUSS_SCALAR_IN_ITS_OWN_NONLINEAR_NORMAL_CHART_IS_PAID_BY_ITS_TRUE_GRAM_SHIFT_CURVATU_H4C3380403B_M105
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_ERNS_TANGENTIAL_ZERO_CLOCK_SECTION_PRODUCES_ITS_SIMULTANEOUS_SMOOTH_SPATIAL_GRAM_SHIFT_AND_PRESCRIBED_MAXW_HC2A2DBFD13_M105
import TOD2_FORWARD_KN_ACTUAL_THE_REAL_METRIC_SHIFT_AND_DENSITIZED_CURVATURE_OF_A_POSITIVE_SPATIAL_NORMAL_ROOM_REMAIN_SMOOTH_POSITIVE_NATIVE_QUOTIENT_DATA_IN_THE_SAME_FORWARD_RECHART_M103
import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_RICCI_SCALAR_AND_INTRINSIC_DIVERGENCE_OF_THE_RAISED_CURVATURE_TIMES_SHIFT_IN_ANY_REGULAR_NATIVE_ROOM_EQUAL__H65DA7D2234_M109
import TOD2_FORWARD_KN_ACTUAL_THE_TWO_TRANSFORMED_TRUE_MAXWELL_FORMS_AND_THE_GENUINE_METRIC_HAVE_THE_SAME_VALUES_AND_ALL_FOUR_PHYSICAL_NORMAL_READING_H70DC930A7A_M108
import TOD2_FORWARD_KN_ACTUAL_THE_SYMMETRIZED_TRUE_GAUSS_SHAPE_OF_THE_ONE_NATIVE_POINT_MATCHED_MAXWELL_REPRESENTATIVE_AFTER_THE_NONLINEAR_SPATIAL_REC_H886E9995BF_M111
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic StationaryRicci StationaryRotation StationaryTransform StationaryPrimitive SpatialChartCovariance ChartCovariance PairedGeometry SpinClifford SwitchedFlux KNConverse
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_native_nonstatic_scalar_Gauss_law_is_preserved_by_equality_of_the_metric_scalar_its_signed_divergence_full_corrected_shape_and_all_original_fields_and_potential_values
    (r₀ r₁ d₀ d₁ N:ℝ) (K₀ K₁:M3) (X₀ X₁ c₀ c₁ b₀ b₁ m₀ m₁ e₀ e₁ a₀ a₁:Tangent) (q z:ℂ)
    (hr:r₀=r₁) (hd:d₀=d₁) (hK:K₀=K₁) (hX:X₀=X₁) (hc:c₀=c₁)
    (hb:b₀=b₁) (hm:m₀=m₁) (he:e₀=e₁) (ha:a₀=a₁)
    (h:r₀/2=sq3 a₀+sq3 m₀+(sq3 e₀+sq3 b₀)+(matrixSq K₀-(∑i:Ix3,K₀ i i)^2)/2-d₀-
      (N^2*sq3 c₀+(dot3 X₀ c₀)^2)/4+dot3 c₀ (z.re • m₀+qRaw q.re q.im e₀ b₀-z.im • a₀)):
    r₁/2=sq3 a₁+sq3 m₁+(sq3 e₁+sq3 b₁)+(matrixSq K₁-(∑i:Ix3,K₁ i i)^2)/2-d₁-
      (N^2*sq3 c₁+(dot3 X₁ c₁)^2)/4+dot3 c₁ (z.re • m₁+qRaw q.re q.im e₁ b₁-z.im • a₁):=by
  subst r₁;subst d₁;subst K₁;subst X₁;subst c₁;subst b₁;subst m₁;subst e₁;subst a₁
  exact h
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_native_nonstatic_scalar_Gauss_law_is_preserved_by_equality_of_the_metric_scalar_its_signed_divergence_full_corrected_shape_and_all_original_fields_and_potential_values
