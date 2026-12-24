import C30RSeatEndsTheRankOneExtremeModelOfTheActualSharpErnstFamilyHasItsOwnTrueAreaAndExactHorizontalUnitNormalFluxInOneOriginalAngularRoom
import C30RTod5TheSameDegenerateNativeModelPaysAnAbsoluteInverseClockMarginOnTheWholePhysicalAngularBodyR3
import C30RSeatEndsTheActualNormalizedAnnularMaterialWriterOfTheChargedEndIsExactlyItsOriginalScaledGaussianWriterInEveryGenuineReceivingChartAfterOneBoundedCorotatingPhaseR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Tod4 Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "A2" => (ℝ×ℝ)
local notation "u₀" => (((1:ℝ),0):A2)
local notation "u₁" => (((0:ℝ),1):A2)

private theorem decompose_the_original_two_angular_columns (g:A2→L[ℝ]A2→L[ℝ]ℝ)(u v:A2):
 g u v=u.1*v.1*g u₀ u₀+u.1*v.2*g u₀ u₁+u.2*v.1*g u₁ u₀+u.2*v.2*g u₁ u₁:=by
 have decomp(w:A2):w=w.1 • u₀+w.2 • u₁:=by ext <;>simp
 conv_lhs => rw [decomp u,decomp v]
 simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul];ring

/-- Exact physical inverse of the limiting metric, independent of the
angular shear at the point. The matrix read is that of the actual limit
on the four axes of the registered scaled temporal frame. -/
theorem the_true_static_time_extreme_model_written_in_the_original_four_native_axes_has_its_actual_negative_determinant_and_exact_inverse_clock_square
 (g:A2→L[ℝ]A2→L[ℝ]ℝ)(w:A2)(Γ x:ℝ)(gp:0<Γ)(xp:0<x)(sym:∀u v,g u v=g v u)
 (pos:0<originalSharpAngularGramDet g):
 let M:Matrix Ix4 Ix4 ℝ:=fun a b=>actualNHDegenerateStaticTimeModel g Γ x w
   (originalLinearPhaseReading (eAxis a)) (originalLinearPhaseReading (eAxis b))
 M.det= -(Γ^2)*originalSharpAngularGramDet g ∧ M.det<0 ∧
 (M⁻¹) 0 0= -(1/(Γ*x^2)) ∧ c30rTod5ActualClockDualSquare M stationTime= -(1/(Γ*x^2)):=by
 intro M
 let γ:Matrix (Fin 2) (Fin 2) ℝ:=!![g u₀ u₀,g u₀ u₁;g u₁ u₀,g u₁ u₁]
 let W:Fin 2→ℝ:=![w.1,w.2]
 have gd:γ.det=originalSharpAngularGramDet g:=by
   rw [Matrix.det_fin_two];simp [γ,originalSharpAngularGramDet,sym u₁ u₀,pow_two]
 have meq:M=c30rTod5DegenerateStationaryPhysicalMatrix Γ x γ W 0:=by
   ext i j
   change actualNHDegenerateStaticTimeModel g Γ x w _ _=_
   unfold actualNHDegenerateStaticTimeModel
   rw [decompose_the_original_two_angular_columns]
   fin_cases i <;>fin_cases j <;>
     simp [originalLinearPhaseReading,chargedGaussianAngleProjection,axisRead,eAxis,
       c30rTod5DegenerateStationaryPhysicalMatrix,c30rTod5DegenerateStationaryDiagonal,c30rTod5DegenerateStationaryShear,
       Matrix.mul_apply,Fin.sum_univ_four,γ,W] <;>ring
 obtain ⟨det,_,col,_⟩:=c30rTod5_the_same_degenerate_stationary_matrix_has_its_true_volume_and_exact_time_and_radial_inverse_columns Γ x γ W 0 gp xp (gd ▸ pos)
 rw [←meq,gd] at det;rw [←meq] at col
 have d:M.det<0:=det ▸ mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos gp)) pos
 have k:(M⁻¹) 0 0= -(1/(Γ*x^2)):=by simpa [neg_div] using col 0
 have clock:c30rTod5ActualClockDualSquare M stationTime=(M⁻¹) 0 0:=by
   unfold c30rTod5ActualClockDualSquare frameTwoEval
   simp only [Matrix.mulVec,dotProduct,stationTime,Fin.sum_univ_succ,Fin.succ_ne_zero,ite_true,ite_false,
     zero_mul,mul_zero,one_mul,mul_one,Finset.sum_const_zero,add_zero]
 exact ⟨det,d,k,clock.trans k⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_static_time_extreme_model_written_in_the_original_four_native_axes_has_its_actual_negative_determinant_and_exact_inverse_clock_square
