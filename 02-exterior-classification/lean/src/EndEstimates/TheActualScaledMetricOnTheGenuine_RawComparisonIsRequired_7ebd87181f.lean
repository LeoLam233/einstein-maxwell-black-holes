import C30RTod6TheGenuineClosedShouldersOfEveryOrdinaryAndMixedPositiveEndKeepTheirMeasuredMovingAngularMetricTheirOriginalRadialUnitsAndBothComparisonSignsOnTheSameParameterSolve
import C30RSeatEndsTheTwoActualNormalRatiosOfTheWholeMovingPositiveRindlerCapGiveItsExactStaticComparisonMetricAndTheSameAngularColumnsAtEveryClockValueR3
namespace EMClassification.C30RSeatEnds
open Set Function Filter Matrix Tod4 Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "Bil" => (Ω→L[ℝ]Ω→L[ℝ]ℝ)
private theorem sameWritten00IsItsActualTimePair6 (f:E→E)(Z:Cov2)(z:E)(df:DifferentiableAt ℝ f z):
 ((actualChartJacobian f z).transpose*Z (f z)*actualChartJacobian f z) 0 0=
 actualFillingPair4 (Z (f z)) (fderiv ℝ f z (eAxis 0)) (fderiv ℝ f z (eAxis 0)):=by
 simp only [Matrix.mul_apply,Matrix.transpose_apply,actualFillingPair4,Finset.sum_mul,actual_axis_jacobian f z df]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro a _
 apply Finset.sum_congr rfl
 intro b _
 ring

/-- The comparison uses the active physical tensor itself. Its true time
column is transported by this very same f; no bound on an unblended
tensor and no artificial second tetrad occurs. -/
theorem c30rTod6_the_actual_active_switch_jet_prices_the_physical_time_leg_of_its_same_compensated_map_by_the_exact_stationary_height_on_the_original_moving_mark
 (μ ν κ s ε C:ℝ)(h:ℝ→Ω→ℝ)(g:ℝ→Ω→Bil)(center:Ω)(f:E→E)(Z G:Cov2)(z:E)
 (df:DifferentiableAt ℝ f z)
 (pos:G z=ε⁻¹^2 • ((actualChartJacobian f z).transpose*Z (f z)*actualChartJacobian f z)):
 let cap:=fun (l:ℝ)(m:Ω)(i j:Ix4)=>h l m*((eAxis i 0*eAxis j 1+eAxis i 1*eAxis j 0)/2+
   g l m (eAxis i 2,eAxis i 3) (eAxis j 2,eAxis j 3))
 let model:=actualMeasuredRindlerCapInItsMovingAngularRatio cap (actualTwoRatioRindlerShape μ ν κ) center ε s
 let foot:=center+ε • (z 2,z 3)
 let v:=fderiv ℝ f z (eAxis 0)
 ‖actualPhysicalFullMetricJet G z-actualPhysicalFullMetricJet model z‖≤C*ε→
 |ε⁻¹^2*actualFillingPair4 (Z (f z)) v v+h s foot*(μ*ν)*(κ*z 1)^2|≤C*ε:=by
 intro cap model foot v price
 have zero:((0,0):Ω)=0:=rfl
 have ref:model z 0 0= -(h s foot*(μ*ν)*(κ*z 1)^2):=by
   have val:=the_true_all_time_rindler_comparison_pays_its_lapse_and_radial_and_screen_blocks_at_the_actual_moving_mark_without_setting_either_normal_ratio_equal_to_one
       μ ν κ h g s ε center z (0:Ix4) (0:Ix4)
   calc model z 0 0=_:=val
        _=_:=by simp [foot,eAxis,axisRead,zero] <;> ring
 let Δ:=actualPhysicalFullMetricJet G z-actualPhysicalFullMetricJet model z
 have four:‖G z-model z‖≤‖Δ‖:=by
   change ‖Δ.1‖≤max ‖Δ.1‖ ‖Δ.2‖
   exact le_max_left _ _
 have component:‖(G z-model z) (0:Ix4) (0:Ix4)‖≤‖G z-model z‖:=
   (norm_le_pi_norm ((G z-model z) (0:Ix4)) (0:Ix4)).trans (norm_le_pi_norm (G z-model z) (0:Ix4))
 have near:|G z 0 0 - model z 0 0|≤C*ε:=by
   simpa only [Matrix.sub_apply,Real.norm_eq_abs] using component.trans (four.trans price)
 have true00:G z 0 0=ε⁻¹^2*actualFillingPair4 (Z (f z)) v v:=by
   rw [pos]
   change ε⁻¹^2*((actualChartJacobian f z).transpose*Z (f z)*actualChartJacobian f z) 0 0=_
   rw [sameWritten00IsItsActualTimePair6 f Z z df]
 rw [true00,ref,sub_neg_eq_add] at near
 exact near

/-- For each compact family one positive lower clock coefficient and the
already measured O(ε) error give one actual negative margin on both shoulders,
using that the physical ratio lies in [1/2,1]. -/
theorem c30rTod6_the_compensated_physical_phase_on_the_same_positive_end_is_strictly_timelike_at_all_sufficiently_late_scales_with_its_original_uniform_margin
 (κ h₀ C:ℝ)(kp:0<κ)(hp:0<h₀)(cp:0≤C):
 ∃δ>0,∀ε∈Ioo (0:ℝ) δ,∀h≥h₀,∀r∈Icc (1/2:ℝ) 1,∀v:ℝ,
 |ε⁻¹^2*v+h*(κ*r)^2|≤C*ε→ ε⁻¹^2*v≤ -(h₀*κ^2/8) ∧ v<0:=by
 let m:=h₀*κ^2/8
 have mp:0<m:=by dsimp [m];positivity
 have den:0<1+C:=by linarith
 refine ⟨m/(1+C),div_pos mp den,?_⟩
 intro ε eps h hbound r hr v error
 have small:= (lt_div_iff₀ den).mp eps.2
 have unit:(1/2:ℝ)≤r:=hr.1
 have rate:1/4≤r^2:=by nlinarith only [unit,sq_nonneg (r-1/2)]
 have h0k:0≤h₀*κ^2:=mul_nonneg hp.le (sq_nonneg _)
 have min₁:=mul_le_mul_of_nonneg_left rate h0k
 have min₂:=mul_le_mul_of_nonneg_right hbound (sq_nonneg (κ*r))
 have upper:=le_of_abs_le error
 have finish:ε⁻¹^2*v≤ -m:=by
   dsimp [m] at small ⊢
   nlinarith only [upper,min₁,min₂,small,eps.1]
 refine ⟨finish,?_⟩
 by_contra! hnon
 have hn:=mul_nonneg (sq_nonneg ε⁻¹) hnon
 exact (not_lt_of_ge hn) (finish.trans_lt (neg_lt_zero.mpr mp))
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_active_switch_jet_prices_the_physical_time_leg_of_its_same_compensated_map_by_the_exact_stationary_height_on_the_original_moving_mark
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_compensated_physical_phase_on_the_same_positive_end_is_strictly_timelike_at_all_sufficiently_late_scales_with_its_original_uniform_margin
