import C30RTod6TheActualBaseMetricLapseOfArbitrarilyTiltedRecedingFiniteGraphsConvergesToTheTrueLapseOfTheirSameRegularPhysicalLimit
import C30RTod6TheSameFutureNormalAndAffineTimeObserverHaveIdenticalAnglesInTheTwoPhysicalRadiusAndAngularCentersAndPayOneAnnularSlopePrice

namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix Tod4 Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinWeak Tod3.SpinClifford
open scoped BigOperators Topology
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
/-- The written d(time) observes the actual normal, with the norm determined by
the inverse of the same real metric rather than an independently chosen frame. -/
private theorem tod6_actual_normal_clock_applies_at_its_limit (G:Cov2)(z n:E)(det:IsUnit (G z).det)(clock:0≤graphActualClockSquare G (axisRead 0) z):
 -chartB G z n (graphActualTemporalObserver G (axisRead 0) z)=
 (Real.sqrt (graphActualClockSquare G (axisRead 0) z))⁻¹*n 0:=by
 rw [graphActualTemporalObserver,map_smul,smul_eq_mul,actualGraph_clockGradient_written G (axisRead 0) z det n,(axisRead 0).fderiv,show axisRead 0 n=n 0 from rfl]
 rw [Real.sqrt_eq_rpow,←Real.rpow_neg clock] <;> ring

/-- Retain the physical punctured comparison's *actual* observer-angle bound
and its pressure floor. Neither strict spacelikeness nor an angle of the limit
is imposed. The inverse and all four moving normal components are read from
the same sixteen metric coefficients and the same three first derivatives. -/
theorem c30rTod6_the_true_maximal_height_sequence_retains_its_original_angular_boost_and_strict_pressure_on_its_own_punctured_spacetime_limit
 (G:ℕ→Cov2)(G₀:Cov2)(p:ℕ→GraphSlopeField)(p₀:GraphSlopeField)(z:ℕ→E)(z₀:E)
 (det:IsUnit (G₀ z₀).det)
 (coeff:∀i j:Ix4,Tendsto (fun n=>G n (z n) i j) atTop (𝓝 (G₀ z₀ i j)))
 (slope:∀i:Ix3,Tendsto (fun n=>p n (z n) i) atTop (𝓝 (p₀ z₀ i)))
 (m L M:ℝ)(mp:0<m)(lp:0<L)
 (observed:∀ᶠ n in atTop,m≤stationaryGraphPressure (G n) (p n) (z n) ∧
  L≤graphActualClockSquare (G n) (axisRead 0) (z n) ∧
  -chartB (G n) (z n) (stationaryGraphNormalCoord (G n) (p n) (z n)) (graphActualTemporalObserver (G n) (axisRead 0) (z n))≤M):
 m≤stationaryGraphPressure G₀ p₀ z₀ ∧ L≤graphActualClockSquare G₀ (axisRead 0) z₀ ∧
 (∀i:Ix4,Tendsto (fun n=>stationaryGraphNormalCoord (G n) (p n) (z n) i) atTop (𝓝 (stationaryGraphNormalCoord G₀ p₀ z₀ i))) ∧
 Tendsto (fun n=>-chartB (G n) (z n) (stationaryGraphNormalCoord (G n) (p n) (z n)) (graphActualTemporalObserver (G n) (axisRead 0) (z n))) atTop
   (𝓝 (-chartB G₀ z₀ (stationaryGraphNormalCoord G₀ p₀ z₀) (graphActualTemporalObserver G₀ (axisRead 0) z₀))) ∧
 -chartB G₀ z₀ (stationaryGraphNormalCoord G₀ p₀ z₀) (graphActualTemporalObserver G₀ (axisRead 0) z₀)≤M:=by
 obtain ⟨I,P⟩:=c30rTod6_the_same_sixteen_true_graph_coefficients_and_three_moving_slopes_pay_the_inverse_and_pressure_limits G G₀ p p₀ z z₀ det coeff slope
 have lower:=observed.mono (fun _ h=>h.1)
 have pos:m≤stationaryGraphPressure G₀ p₀ z₀:=le_of_tendsto_of_tendsto tendsto_const_nhds P lower
 obtain ⟨_,_,N⟩:=actualGraph_same_tilted_inverse_and_slope_preserve_pressure_and_normal G G₀ p p₀ z z₀ I slope m mp lower
 let c:=fun n=>graphActualClockSquare (G n) (axisRead 0) (z n)
 let c₀:=graphActualClockSquare G₀ (axisRead 0) z₀
 have C:Tendsto c atTop (𝓝 c₀):=by
   simpa only [c,c₀,c30rTod5_the_actual_affine_time_covector_has_exactly_the_negative_inverse_time_slot_of_its_written_physical_metric] using (I 0 0).neg
 have cl:L≤c₀:=le_of_tendsto_of_tendsto tendsto_const_nhds C (observed.mono (fun _ h=>h.2.1))
 have cs:Tendsto (fun n=>(Real.sqrt (c n))⁻¹) atTop (𝓝 (Real.sqrt c₀)⁻¹):=
   (Real.continuous_sqrt.continuousAt.tendsto.comp C).inv₀ (Real.sqrt_pos.mpr (lp.trans_le cl)).ne'
 have angle:Tendsto (fun n=>-chartB (G n) (z n) (stationaryGraphNormalCoord (G n) (p n) (z n)) (graphActualTemporalObserver (G n) (axisRead 0) (z n))) atTop
   (𝓝 (-chartB G₀ z₀ (stationaryGraphNormalCoord G₀ p₀ z₀) (graphActualTemporalObserver G₀ (axisRead 0) z₀))):=by
   rw [tod6_actual_normal_clock_applies_at_its_limit _ _ _ det (lp.trans_le cl).le]
   apply (cs.mul (N 0)).congr'
   filter_upwards [observed] with n hn
   exact (tod6_actual_normal_clock_applies_at_its_limit _ _ _ (c30rTod6_a_true_positive_stationary_graph_pressure_already_forces_a_nonsingular_native_metric_at_its_event (G n) (p n) (z n) (mp.trans_le hn.1)) (lp.trans_le hn.2.1).le).symm
 exact ⟨pos,cl,N,angle,le_of_tendsto angle (observed.mono (fun _ h=>h.2.2))⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_true_maximal_height_sequence_retains_its_original_angular_boost_and_strict_pressure_on_its_own_punctured_spacetime_limit
