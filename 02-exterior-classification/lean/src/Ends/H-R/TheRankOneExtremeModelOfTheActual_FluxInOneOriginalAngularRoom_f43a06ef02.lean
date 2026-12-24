import C30RSeatEndsTheActualRankOneSharpScreenHasExactlyItsOriginalAngularAreaTimesTheCanonicalDilatonDividedByTheSameStationaryDenominatorR2
import C30RTod5TheSameDegenerateModelGraphHasItsActualRadialCurrentAndBothInheritedAngularContributionsHaveZeroDivergenceR3
namespace EMClassification.C30RSeatEnds
open Set Function Tod4
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false
local notation "A2" => (ℝ×ℝ)
local notation "e₀" => (((1:ℝ),0):A2)
local notation "e₁" => (((0:ℝ),1):A2)


/-- The horizontal future unit normal, multiplied by the actual volume
density of the stationary model.  These are its radial and angular
components in the original scaled co-rotating frame, rather than a
divergence-free current chosen independently of the metric. -/
def originalExtremeModelHorizontalNormalDensity (G:A2→L[ℝ]A2→L[ℝ]ℝ)(Γ x d:ℝ)(W:A2):ℝ×A2:=
 let a:=actualNHDegenerateTimeDual Γ x W
 let p:=-actualNHDegenerateStaticTimeModel G Γ x W a a
 ((Γ*d)*(-a.2.1/Real.sqrt p),(-(Γ*d)/Real.sqrt p) • a.2.2)

theorem the_actual_horizontal_future_unit_normal_and_area_of_the_Ernst_rank_one_extreme_metric_give_precisely_the_weighted_original_angular_current_and_zero_radial_flux
 (g:A2→L[ℝ]A2→L[ℝ]ℝ)(V W:A2)(sym:∀u v,g u v=g v u)(pos:∀u,u≠0→0<g u u)
 (l H Γ r:ℝ)(hl:0≤l)(hp:0<H)(gp:0<Γ)(rp:0<r):
 let a:=H/(1+l*g V V)
 let n:=Real.sqrt (H*Γ)*a
 let γ:=H • c30rTod5NativeSharpEndScreen g V l
 let d:=Real.sqrt (originalSharpAngularGramDet g)
 let dSharp:=Real.sqrt (originalSharpAngularGramDet γ)
 dSharp=a*d ∧ dSharp • W=a • (d • W) ∧
 originalExtremeModelHorizontalNormalDensity γ (H*Γ) r dSharp W=(0,-n • (d • W)):=by
 intro a n γ d dSharp
 have area:dSharp=a*d:=(the_actual_Ernst_rank_one_angular_screen_has_its_exact_two_dimensional_determinant_and_its_own_area_density_in_the_same_real_frame g V sym pos l H hl hp).2.2.2
 have h:=c30rTod5_the_same_degenerate_barrier_has_the_actual_radial_and_both_stationary_angular_density_currents γ (H*Γ) r dSharp 0 (mul_pos hp gp) rp W (0:A2) (by norm_num)
 dsimp only at h
 simp only [zero_smul,sub_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,Real.sqrt_one,div_one,smul_zero,add_zero] at h
 refine ⟨area,?_,Prod.ext ?_ ?_⟩
 · rw [area,smul_smul]
 · exact h.1
 · change (-(H*Γ*dSharp)/Real.sqrt (-actualNHDegenerateStaticTimeModel γ (H*Γ) r W (actualNHDegenerateTimeDual (H*Γ) r W) (actualNHDegenerateTimeDual (H*Γ) r W))) • (actualNHDegenerateTimeDual (H*Γ) r W).2.2=_
   rw [h.2,area,smul_smul]
   have w:-(a*d*Real.sqrt (H*Γ))=(-n)*d:=by dsimp only [n];ring
   rw [w]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_horizontal_future_unit_normal_and_area_of_the_Ernst_rank_one_extreme_metric_give_precisely_the_weighted_original_angular_current_and_zero_radial_flux
