import C30RTod5TheSameOriginalFiniteCorotatingSectionSuppliesItsBoundedSmoothRoofAndExactOldOrbitOnEveryTrueZoomR3
import C30RTod5TheGenuineNondegenerateReferenceCapPaysOneCompleteIndependentAngularAndRadialWeightedAngleRoomOnAllItsTrueSmallScales

namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel

/-- The same fixed rectangular comparison box eventually lies inside the
real physical end and its actual receiving angular chart. The angular
center may vary in an independent fixed neighborhood, not one shrunk
with the radius of the blowup. The radius threshold controls any of the
original positive normal flight domains, without recutting the orbit. -/
theorem c30rTod5_the_original_deep_finite_comparison_rectangle_has_one_uniform_physical_radius_and_angle_buffer_for_every_small_zoom
    (D:Set Ω)(Do:IsOpen D)(y₀:Ω)(yD:y₀∈D)
    (B R A l ρmax:ℝ)(A0:0≤A)(ρp:0<ρmax):
    let Z:=c30rTod5ClosedRectangularPhysicalComparisonBox B R A
    ∃δ>0,∀y∈closedBall y₀ δ,∀ε∈Ioc (0:ℝ) δ,∀z∈Z,
      let r:=c30rTod5FiniteZoomMaterialRadius ε z
      0<r ∧ r<ρmax ∧ l< -Real.log r ∧ c30rTod5FiniteZoomMaterialAngle y ε z∈D:=by
  intro Z
  obtain ⟨a,ap,ad⟩:=Metric.isOpen_iff.mp Do y₀ yD
  let b:=min ρmax (Real.exp (-l))
  have bp:0<b:=lt_min ρp (Real.exp_pos _)
  let δ:=min (a/(2*(1+A))) (b/(2*Real.exp R))
  have Apos:0<1+A:=by linarith only [A0]
  have Dp:0<δ:=lt_min (div_pos ap (mul_pos (by norm_num) Apos))
    (div_pos bp (mul_pos (by norm_num) (Real.exp_pos _)))
  refine ⟨δ,Dp,?_⟩
  intro y Y ε ep z Zz r
  have rpos:0<r:=mul_pos ep.1 ((Real.exp_pos _).trans_le Zz.2.1.1)
  have rb:r<b:=by
    have d:ε≤b/(2*Real.exp R):=ep.2.trans (min_le_right _ _)
    have le₀:(ε*(2*Real.exp R))≤b:=(le_div_iff₀ (by positivity : 0<2*Real.exp R)).mp d
    have zz:axisRead 1 z≤Real.exp R:=Zz.2.1.2
    have le₁:r≤ε*Real.exp R:=mul_le_mul_of_nonneg_left zz ep.1.le
    have le₂:ε*Real.exp R≤b/2:=by linarith only [le₀]
    exact le₁.trans_lt (le₂.trans_lt (half_lt_self bp))
  have deep:l< -Real.log r:=by
    have h:r<Real.exp (-l):=rb.trans_le (min_le_right _ _)
    have z:=Real.log_lt_log rpos h
    rw [Real.log_exp] at z
    linarith only [z]
  have ev:‖(axisRead 2 z,axisRead 3 z)‖≤A:=by
    rw [Prod.norm_def, max_le_iff]
    exact ⟨by simpa only [Real.norm_eq_abs] using (abs_le.mpr Zz.2.2.1),
      by simpa only [Real.norm_eq_abs] using (abs_le.mpr Zz.2.2.2)⟩
  have yL:‖y-y₀‖≤δ:=by simpa only [mem_closedBall,dist_eq_norm] using Y
  have δa:δ*(2*(1+A))≤a:=
    (le_div_iff₀ (mul_pos (by norm_num : 0<(2:ℝ)) Apos)).mp (min_le_left _ _)
  have ang:dist (c30rTod5FiniteZoomMaterialAngle y ε z) y₀<a:=by
    rw [dist_eq_norm]
    change ‖y+ε • (axisRead 2 z,axisRead 3 z)-y₀‖<a
    have eq:y+ε • (axisRead 2 z,axisRead 3 z)-y₀=(y-y₀)+ε • (axisRead 2 z,axisRead 3 z):=by abel
    rw [eq]
    apply (norm_add_le _ _).trans_lt
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ep.1]
    have a₂:ε*‖(axisRead 2 z,axisRead 3 z)‖≤δ*A:=
      mul_le_mul ep.2 ev (norm_nonneg _) Dp.le
    have fixed:δ+δ*A≤a/2:=by linarith only [δa]
    exact (add_le_add yL a₂).trans_lt (fixed.trans_lt (half_lt_self ap))
  exact ⟨rpos,rb.trans_le (min_le_left _ _),deep,ad ang⟩

theorem c30rTod5_the_actual_small_finite_radius_lies_in_both_original_ordinary_and_mixed_positive_flight_domains
    (κ η B:ℝ)(kp:0<κ)(ηp:0<η):
    ∃δ>0,∀r∈Ioo (0:ℝ) δ,∀t:ℝ,|t|≤B→
      (κ/2)*r^2<η ∧ r∈Ioo (0:ℝ) η ∧
      (r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η:=by
  let δ:=min 1 (min (η/(1+κ)) (min η (η/Real.exp (κ*B))))
  have κp:0<1+κ:=add_pos zero_lt_one kp
  have d:0<δ:=lt_min zero_lt_one (lt_min (div_pos ηp κp)
    (lt_min ηp (div_pos ηp (Real.exp_pos _))))
  refine ⟨δ,d,?_⟩
  intro r rr t ht
  have r1:r<1:=rr.2.trans_le (min_le_left _ _)
  have rη:r<η:=rr.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have rk:r<η/(1+κ):=rr.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have re:r<η/Real.exp (κ*B):=rr.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have r12:r^2<r:=by nlinarith only [mul_pos rr.1 (sub_pos.2 r1)]
  have inA:r*(1+κ)<η:=(lt_div_iff₀ κp).mp rk
  have ek:r*Real.exp (κ*B)<η:=(lt_div_iff₀ (Real.exp_pos _)).mp re
  have hk₁:κ*t≤κ*B:=mul_le_mul_of_nonneg_left ((le_abs_self _).trans ht) kp.le
  have hk₂:-(κ*t)≤κ*B:=by rw [←mul_neg];exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans ht) kp.le
  refine ⟨?_,⟨rr.1,rη⟩,⟨⟨mul_pos rr.1 (Real.exp_pos _),?_⟩,⟨mul_pos rr.1 (Real.exp_pos _),?_⟩⟩⟩
  · have v:κ/2*r^2<κ/2*r:=mul_lt_mul_of_pos_left r12 (half_pos kp)
    nlinarith only [v,inA,mul_pos rr.1 kp,rr.1]
  · exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hk₁) rr.1.le).trans_lt ek
  · exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hk₂) rr.1.le).trans_lt ek

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_deep_finite_comparison_rectangle_has_one_uniform_physical_radius_and_angle_buffer_for_every_small_zoom
#print axioms EMClassification.Tod4.c30rTod5_the_actual_small_finite_radius_lies_in_both_original_ordinary_and_mixed_positive_flight_domains
