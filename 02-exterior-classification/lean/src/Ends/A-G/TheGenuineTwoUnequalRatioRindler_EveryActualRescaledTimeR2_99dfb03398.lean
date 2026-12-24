import C30RSeatEndsTheTrueAngularBlowupOfASignedNondegenerateRoomCancelsBothPowersOfThePhysicalRadiusInItsActualFourDimensionalPullbackR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix ClassificationInput Tod4 Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
/-- Differentiating the two *actual* ratios does not permit dropping μ or ν.
The normal velocities have opposite signs and the two angular velocities
are the same unmodified receiving coordinates. -/
theorem the_actual_two_ratio_rindler_blowup_writes_its_exact_four_Jacobian_columns_at_every_clock_value
    (μ ν κ:ℝ)(z v:E):
 fderiv ℝ (actualTwoRatioRindlerShape μ ν κ) z v=
   (μ*Real.exp (κ*z 0)*(v 1+κ*z 1*v 0)) • eAxis 0+
   (ν*Real.exp (-(κ*z 0))*(v 1-κ*z 1*v 0)) • eAxis 1+
   c30rTod5LiftArmScreen (v 2,v 3):=by
 let w:=fun t:ℝ=>z+t • v
 have w0:w 0=z:=by simp [w]
 have wd:HasDerivAt w v 0:=by simpa [w,Pi.add_def] using
    ((hasDerivAt_const (0:ℝ) z).add ((hasDerivAt_id (0:ℝ)).smul_const v))
 have cd(k:Ix4):HasDerivAt (fun t:ℝ=>axisRead k (w t)) (v k) 0:=
    (axisRead k).hasFDerivAt.comp_hasDerivAt 0 wd
 let a:=fun t:ℝ=>μ*axisRead 1 (w t)*Real.exp (κ*axisRead 0 (w t))
 let b:=fun t:ℝ=>ν*axisRead 1 (w t)*Real.exp (-(κ*axisRead 0 (w t)))
 have d0:=((Real.hasDerivAt_exp _).comp (0:ℝ) ((cd 0).const_mul κ))
 have d1:=((Real.hasDerivAt_exp _).comp (0:ℝ) ((cd 0).const_mul κ).neg)
 have ad:HasDerivAt a (μ*Real.exp (κ*z 0)*(v 1+κ*z 1*v 0)) 0:=by
   convert ((cd 1).const_mul μ).mul d0 using 1
   · rfl
   · simp only [Function.comp_apply,Pi.neg_apply,w0];change _=μ*v 1*Real.exp (κ*z 0)+μ*z 1*(Real.exp (κ*z 0)*(κ*v 0));ring
 have bd:HasDerivAt b (ν*Real.exp (-(κ*z 0))*(v 1-κ*z 1*v 0)) 0:=by
   convert ((cd 1).const_mul ν).mul d1 using 1
   · rfl
   · simp only [Function.comp_apply,Pi.neg_apply,w0];change _=ν*v 1*Real.exp (-(κ*z 0))+ν*z 1*(Real.exp (-(κ*z 0))*(-(κ*v 0)));ring
 have ang:=((cd 2).smul_const (eAxis 2)).add ((cd 3).smul_const (eAxis 3))
 have all:=((ad.smul_const (eAxis 0)).add (bd.smul_const (eAxis 1))).add ang
 have js:ContDiff ℝ ∞ (actualTwoRatioRindlerShape μ ν κ):=(both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room μ ν κ).1
 have jac:HasDerivAt ((actualTwoRatioRindlerShape μ ν κ)∘w) (fderiv ℝ (actualTwoRatioRindlerShape μ ν κ) z v) 0:=
   (js.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 wd w0.symm
 exact jac.unique all

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_two_ratio_rindler_blowup_writes_its_exact_four_Jacobian_columns_at_every_clock_value
