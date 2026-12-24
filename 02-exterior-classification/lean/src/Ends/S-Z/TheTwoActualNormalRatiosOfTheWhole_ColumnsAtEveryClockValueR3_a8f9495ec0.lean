import C30RSeatEndsBothKindsOfTheActualMixedEndPayTheUniformCanonicalFirstJetAgainstTheirPhysicalRankOneRindlerCapAtTheVerySameMovingReceivingAngleOnEveryPositiveRatioBandR2
import C30RSeatEndsTheGenuineTwoUnequalRatioRindlerWriterHasBothOfItsExactNormalJacobianColumnsAndItsOriginalAngularColumnsThroughEveryActualRescaledTimeR2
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

private theorem both_actual_angle_columns (g:Bilin)(u v:Ang):
 g u v=u.1*v.1*g u₀ u₀+u.1*v.2*g u₀ u₁+u.2*v.1*g u₁ u₀+u.2*v.2*g u₁ u₁:=by
 have decomp(w:Ang):w=w.1 • u₀+w.2 • u₁:=by ext <;>simp
 conv_lhs => rw [decomp u,decomp v]
 simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul];ring

private theorem same_native_axis_expansion (H:ℝ)(G:Bilin)(u v:E):
  (∑b:Ix4,∑a:Ix4,u a*(H*((eAxis a 0*eAxis b 1+eAxis a 1*eAxis b 0)/2+
       G (eAxis a 2,eAxis a 3) (eAxis b 2,eAxis b 3)))*v b)=
       H*((u 0*v 1+u 1*v 0)/2+G (u 2,u 3) (v 2,v 3)):=by
 rw [both_actual_angle_columns G (u 2,u 3) (v 2,v 3)]
 have zz:((0,0):Ang)=0:=rfl
 simp [Fin.sum_univ_four,eAxis,zz] <;>ring

/-- Actual compensated Rindler comparison, with the two genuine receiving radii
kept separate and the same screen evaluated at the moving receiving mark. -/
theorem the_true_all_time_rindler_comparison_pays_its_lapse_and_radial_and_screen_blocks_at_the_actual_moving_mark_without_setting_either_normal_ratio_equal_to_one
 (μ ν κ:ℝ)(H:ℝ→Ang→ℝ)(G:ℝ→Ang→Bilin)(s ε:ℝ)(c:Ang)(z:E):
 let ψ:=actualTwoRatioRindlerShape μ ν κ
 let cap:=fun (s:ℝ)(x:Ang)(i j:Ix4)=>H s x*((eAxis i 0*eAxis j 1+eAxis i 1*eAxis j 0)/2+
                  G s x (eAxis i 2,eAxis i 3) (eAxis j 2,eAxis j 3))
 let foot:=c+ε • (axisRead 2 z,axisRead 3 z)
 let r:=axisRead 1 z
 ∀i j:Ix4,actualMeasuredRindlerCapInItsMovingAngularRatio cap ψ c ε s z i j=
   H s foot*(μ*ν*(eAxis i 1*eAxis j 1-κ^2*r^2*eAxis i 0*eAxis j 0)+G s foot (eAxis i 2,eAxis i 3) (eAxis j 2,eAxis j 3)):=by
 intro ψ cap foot r i j
 let U:=fderiv ℝ ψ z (eAxis i)
 let V:=fderiv ℝ ψ z (eAxis j)
 have matrixRead:actualMeasuredRindlerCapInItsMovingAngularRatio cap ψ c ε s z i j=
   ∑b:Ix4,∑a:Ix4,U a*cap s foot a b*V b:=by
   let D : Matrix Ix4 Ix4 ℝ := normalizedRindlerShapeJacobian ψ z
   let X : Matrix Ix4 Ix4 ℝ := cap s foot
   change ((D.transpose*X)*D) i j=_
   rw [Matrix.mul_apply]
   apply Finset.sum_congr rfl
   intro b _
   rw [Matrix.mul_apply,Finset.sum_mul]
   rfl
 rw [matrixRead]
 change (∑b:Ix4,∑a:Ix4,U a*(H s foot*((eAxis a 0*eAxis b 1+eAxis a 1*eAxis b 0)/2+
       G s foot (eAxis a 2,eAxis a 3) (eAxis b 2,eAxis b 3)))*V b)=_
 rw [same_native_axis_expansion]
 have slots (v:E): let X:=fderiv ℝ ψ z v
       X 0=μ*Real.exp (κ*z 0)*(v 1+κ*r*v 0) ∧ X 1=ν*Real.exp (-(κ*z 0))*(v 1-κ*r*v 0) ∧
       (X 2,X 3)=(v 2,v 3):=by
   dsimp only
   rw [the_actual_two_ratio_rindler_blowup_writes_its_exact_four_Jacobian_columns_at_every_clock_value]
   simp [r,c30rTod5LiftArmScreen,axisRead,eAxis]
 have ui:=slots (eAxis i)
 have vj:=slots (eAxis j)
 change U 0=_ ∧ U 1=_ ∧ (U 2,U 3)=_ at ui
 change V 0=_ ∧ V 1=_ ∧ (V 2,V 3)=_ at vj
 rw [ui.1,ui.2.1,vj.1,vj.2.1,ui.2.2,vj.2.2,Real.exp_neg]
 field_simp [Real.exp_ne_zero] <;> ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_all_time_rindler_comparison_pays_its_lapse_and_radial_and_screen_blocks_at_the_actual_moving_mark_without_setting_either_normal_ratio_equal_to_one
