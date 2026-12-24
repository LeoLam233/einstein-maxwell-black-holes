import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import C30RSeatEndsTheActualRankOneSharpScreenHasExactlyItsOriginalAngularAreaTimesTheCanonicalDilatonDividedByTheSameStationaryDenominatorR2
namespace EMClassification.C30RSeatEnds
open Set Function Tod4
open scoped ContDiff
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false
local notation "A2" => (ℝ×ℝ)
local notation "e₀" => (((1:ℝ),0):A2)
local notation "e₁" => (((0:ℝ),1):A2)


/-- Real local densities of the transformed original model. No uniform
nonzero angular velocity, restricted amplitude or fixed axis is assumed. -/
theorem the_same_nonnegative_stationary_norm_and_original_three_angular_Ernst_fields_give_smooth_positive_true_area_and_horizontal_slice_density_multipliers
 (s:ℝ)(hs:s∈Icc (0:ℝ) 1)(q a b ψ Γ:A2→ℝ)(z:A2)(q₀:0≤q z)(Γ₀:0<Γ z)
 (qs:ContDiffAt ℝ ∞ q z)(aS:ContDiffAt ℝ ∞ a z)(bS:ContDiffAt ℝ ∞ b z)
 (pS:ContDiffAt ℝ ∞ ψ z)(gs:ContDiffAt ℝ ∞ Γ z):
 let l:=(1-s)/(1+s)
 let den:=fun y:A2=>1+l*q y
 let u:=fun y:A2=>(1+q y+(a y)^2+(b y)^2)/2
 let D:=fun y:A2=>(u y+s*(1-u y))^2+((s-1)*ψ y/2)^2
 let H:=fun y:A2=>(D y/den y)^(-(2/3):ℝ)*D y
 0<H z ∧ 0<den z ∧ 0<H z*Γ z ∧
 ContDiffAt ℝ ∞ (fun y=>H y/den y) z ∧
 ContDiffAt ℝ ∞ (fun y=>Real.sqrt (H y*Γ y)*(H y/den y)) z:=by
 intro l den u D H
 have l₀:0≤l:=div_nonneg (sub_nonneg.mpr hs.2) (by linarith [hs.1])
 have dp:0<den z:=by change 0<1+l*q z;positivity
 have u₀:1/2≤u z:=by dsimp only [u];linarith [sq_nonneg (a z),sq_nonneg (b z)]
 have u₁:0<u z+s*(1-u z):=by nlinarith only [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr u₀),hs.1]
 have D₀:0<D z:=by change 0<(u z+s*(1-u z))^2+((s-1)*ψ z/2)^2;positivity
 have hp:0<H z:=mul_pos (Real.rpow_pos_of_pos (div_pos D₀ dp) _) D₀
 have ds:ContDiffAt ℝ ∞ den z:=contDiffAt_const.add (contDiffAt_const.mul qs)
 have us:ContDiffAt ℝ ∞ u z:=(((contDiffAt_const.add qs).add (aS.pow 2)).add (bS.pow 2)).div_const 2
 have Ds:ContDiffAt ℝ ∞ D z:=((us.add (contDiffAt_const.mul (contDiffAt_const.sub us))).pow 2).add (((contDiffAt_const.mul pS).div_const 2).pow 2)
 have rr:ContDiffAt ℝ ∞ (fun y=>D y/den y) z:=Ds.div ds dp.ne'
 have hh:ContDiffAt ℝ ∞ (fun y=>(D y/den y)^(-(2/3):ℝ)) z:=rr.rpow_const_of_ne (div_pos D₀ dp).ne'
 have hS:ContDiffAt ℝ ∞ H z:=hh.mul Ds
 have Ar:ContDiffAt ℝ ∞ (fun y=>H y/den y) z:=hS.div ds dp.ne'
 exact ⟨hp,dp,mul_pos hp Γ₀,Ar,((hS.mul gs).sqrt (mul_pos hp Γ₀).ne').mul Ar⟩


end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_nonnegative_stationary_norm_and_original_three_angular_Ernst_fields_give_smooth_positive_true_area_and_horizontal_slice_density_multipliers
