import C30RSeatEndsTheTwoActualNormalRatiosOfTheWholeMovingPositiveRindlerCapGiveItsExactStaticComparisonMetricAndTheSameAngularColumnsAtEveryClockValueR3
import C30RSeatEndsTheActualTwoUnequalNormalUnitsAndTheSamePhysicalProjectiveScreenPayTheExactDeterminantAndTimeInverseOfTheStaticPositiveGravityBarrierMetricForAllParametersR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix ClassificationInput Tod4 Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ang" => (ℝ×ℝ)
local notation "Bilin" => (Ang→L[ℝ]Ang→L[ℝ]ℝ)
local notation "u₀" => (((1:ℝ),0):Ang)
local notation "u₁" => (((0:ℝ),1):Ang)


/-- The same zero/positive-scale comparison cap evaluated in its receiving
chart (actual, possibly unequal affine ratios) is temporal at each positive
radius just from the original horizon screen and the original three potentials. -/
theorem the_original_moving_rindler_cap_in_the_true_ratio_coordinates_pays_its_entire_physical_metric_and_inverse_clock_at_every_positive_radial_and_angular_foot
 (γ:Ang→Bilin)(V:Ang→Ang)(tr:Ang→ℝ×ℝ×ℝ)
 (μ ν κ ε s:ℝ)(c:Ang)(z:E)(hm:0<μ)(hn:0<ν)(hk:0<κ)(hr:0<axisRead 1 z)(hs:s∈Icc (0:ℝ) 1):
 let x:=c+ε • (axisRead 2 z,axisRead 3 z)
 let L:=fun (b:ℝ)(u:Ang)=>actualAngularCapCanonicalFactor b (γ u (V u) (V u)) (tr u).1 (tr u).2.1 (tr u).2.2
 let H:=fun (b:ℝ)(u:Ang)=>c30rTod5NativeSharpEndScreen (γ u) (V u) (actualAngularCapJitter b)
 let C₀:=fun (b:ℝ)(u:Ang)(i j:Ix4)=>L b u*((eAxis i 0*eAxis j 1+eAxis i 1*eAxis j 0)/2+
             H b u (eAxis i 2,eAxis i 3) (eAxis j 2,eAxis j 3))
 let M:=actualMeasuredRindlerCapInItsMovingAngularRatio C₀ (actualTwoRatioRindlerShape μ ν κ) c ε s z
 (∀u v,γ x u v=γ x v u)→(∀u,u≠0→0<γ x u u)→
 M=actualUnequalRindlerStaticFourGram (L s x) μ ν κ (axisRead 1 z) (L s x • H s x) ∧ M.transpose=M ∧
 M∈genuineTemporalTerminalMatrixRoom ∧ (M⁻¹) 0 0= -((L s x)*μ*ν*κ^2*(axisRead 1 z)^2)⁻¹:=by
 intro x L H C₀ M sy po
 have weight:0<L s x:=by
   have paid:=the_same_true_Ernst_trace_triple_and_positive_angular_metric_determine_the_whole_smooth_parameter_dependent_inner_cap_with_its_original_value_at_parameter_one
       (univ:Set ℝ) (fun _=>s) (fun _=>1) (fun _=>(tr x).1) (fun _=>(tr x).2.1) (fun _=>(tr x).2.2)
       (fun _=>γ x) (fun _=>V x) contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const (fun _ _=>hs)
       (fun _ _=>⟨zero_lt_one,sy,po⟩)
   exact (paid.2.2.1 0 (mem_univ _)).1
 have l0:0≤actualAngularCapJitter s:=div_nonneg (sub_nonneg.mpr hs.2) (by linarith only [hs.1])
 have R:=the_static_true_two_normal_rindler_barrier_matrix_owns_its_uniformly_temporal_signature_and_its_exact_inverse_clock_for_its_own_unequal_normal_ratios
      (γ x) (V x) sy po (actualAngularCapJitter s) (L s x) μ ν κ (axisRead 1 z) l0 weight hm hn hk hr
 have read:=the_true_all_time_rindler_comparison_pays_its_lapse_and_radial_and_screen_blocks_at_the_actual_moving_mark_without_setting_either_normal_ratio_equal_to_one
    μ ν κ L H s ε c z
 have eq:M=actualUnequalRindlerStaticFourGram (L s x) μ ν κ (axisRead 1 z) (L s x • H s x):=by
   ext i j
   rw [show M i j=_ from read i j]
   have zz:((0,0):Ang)=0:=rfl
   fin_cases i <;>fin_cases j <;>simp [x,actualUnequalRindlerStaticFourGram,eAxis,zz,_root_.smul_apply,smul_eq_mul] <;>ring
 rw [eq];exact ⟨rfl,R.1,R.2.2.2,R.2.2.1⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_moving_rindler_cap_in_the_true_ratio_coordinates_pays_its_entire_physical_metric_and_inverse_clock_at_every_positive_radial_and_angular_foot
