import C30RTod5TheSameActualFixedAlphaExtremeReceivingRoomPaysItsTrueInverseTimeAndVerticalTimelikeMarginsBeforeAnyOldHeightEstimate
import C30RSeatEndsSmallSymmetricLogarithmicTiltsOfTheActualScaledExtremeClockStayInsideOneTrueDualConeOnAnyCompactPositiveRatioRoomUniformlyForAllMaterialTimesR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic Tod3.StationaryRicci Tod3.StationaryTransform
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "M4" => Matrix Ix4 Ix4 ℝ

theorem c30rTod5_the_same_genuine_extreme_zero_logarithmic_tilt_of_its_actual_coordinate_clock_is_exactly_the_native_inverse_time_entry
    (B:M4):c30rTod5ActualClockDualSquare B stationTime=(B⁻¹) 0 0:=by
  simp [c30rTod5ActualClockDualSquare,frameTwoEval,Matrix.mulVec,dotProduct,stationTime,Fin.sum_univ_succ]

/-- Extract the actual inverse coordinate entry from the zero tilt of
the same compact physical native model. No auxiliary clock or unknown
future direction is supplied to get this negative matrix slot. -/
theorem c30rTod5_the_true_native_negative_time_slot_of_the_actual_extreme_metric_is_uniform_on_the_same_compact_positive_material_footprint
    (G:ℝ→Cov2)(L:ℝ×Ω→M4)(K:Set (ℝ×Ω))(Kc:IsCompact K)
    (pos:∀p∈K,0<p.1)(lc:ContinuousOn L K)
    (inv:∀p∈K,(L p).det<0 ∧ ((L p)⁻¹) 0 0<0)
    (η:ℝ)(ηp:0<η)
    (price:∀i j:Ix4,∃B≥0,∀ε∈Ioo (0:ℝ) η,∀z:E,(axisRead 1 z,chargedGaussianAngleProjection z)∈K→
      |G ε z i j-L (axisRead 1 z,chargedGaussianAngleProjection z) i j|≤B*ε):
    ∃δ>0,δ≤η ∧ ∃m>0,∀ε∈Ioo (0:ℝ) δ,∀z:E,(axisRead 1 z,chargedGaussianAngleProjection z)∈K→
      (G ε z).det<0 ∧ ((G ε z)⁻¹) 0 0≤ -m:=by
  obtain ⟨δ,dp,c,cp,m,mp,de,b⟩:=
    one_compact_positive_ratio_and_angular_window_controls_every_true_logarithmic_tilt_of_the_entire_scaled_clock_for_both_signs_and_all_material_times
      K Kc pos L lc (fun p hp=>⟨(inv p hp).1,by
        rw [c30rTod5_the_same_genuine_extreme_zero_logarithmic_tilt_of_its_actual_coordinate_clock_is_exactly_the_native_inverse_time_entry]
        exact (inv p hp).2⟩) G η ηp price
  refine ⟨δ,dp,de,m,mp,?_⟩
  intro ε eε z hz
  simpa only [zero_smul,add_zero,
    c30rTod5_the_same_genuine_extreme_zero_logarithmic_tilt_of_its_actual_coordinate_clock_is_exactly_the_native_inverse_time_entry]
    using (b ε eε z hz 0 (by simpa only [abs_zero] using cp.le))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_genuine_extreme_zero_logarithmic_tilt_of_its_actual_coordinate_clock_is_exactly_the_native_inverse_time_entry
#print axioms EMClassification.Tod4.c30rTod5_the_true_native_negative_time_slot_of_the_actual_extreme_metric_is_uniform_on_the_same_compact_positive_material_footprint
