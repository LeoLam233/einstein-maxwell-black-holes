import C30RSeatEndsTheActuallyMeasuredStaticTimeExtremeModelHasItsOwnNegativeDeterminantAndExactInverseClockColumnInTheNativeFourAxesR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Tod4 Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)

def originalSharpExtremeTimelikeLine (x:ℝ)(w:Ω):Ix4→ℝ:=![1,0,-(x*w.1),-(x*w.2)]

/-- All four components of the geometric line. The angular part is -xW,
not zero in a moving reference. This normalization has dt=1. -/
theorem the_lapse_scaled_time_line_with_its_genuine_negative_angular_drift_has_exact_negative_square_in_the_full_degenerate_Ernst_model
 (g:Ω→L[ℝ]Ω→L[ℝ]ℝ)(Γ x:ℝ)(w:Ω)(gp:0<Γ)(xp:0<x):
 let M:Matrix Ix4 Ix4 ℝ:=fun i j=>actualNHDegenerateStaticTimeModel g Γ x w
   (originalLinearPhaseReading (eAxis i)) (originalLinearPhaseReading (eAxis j))
 let V:=originalSharpExtremeTimelikeLine x w
 (M *ᵥ V=fun i=>if i=0 then -(Γ*x^2) else 0) ∧
 frameTwoEval M V V= -(Γ*x^2) ∧ frameTwoEval M V V<0:=by
 intro M V
 let u:Ω:=(1,0)
 let v:Ω:=(0,1)
 have decomp(z:Ω):z=z.1 • u+z.2 • v:=by ext <;>simp [u,v]
 let gram (z q:Ω):ℝ:=z.1*q.1*g u u+z.1*q.2*g u v+z.2*q.1*g v u+z.2*q.2*g v v
 have read(z q:Ω):g z q=gram z q:=by
   dsimp only [gram]
   conv_lhs=>rw [decomp z,decomp q]
   simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul];ring
 have cols:M *ᵥ V=fun i=>if i=0 then -(Γ*x^2) else 0:=by
   ext i
   unfold Matrix.mulVec dotProduct
   simp only [Fin.sum_univ_four,M,actualNHDegenerateStaticTimeModel,read]
   fin_cases i <;>simp [gram,V,originalSharpExtremeTimelikeLine,originalLinearPhaseReading,chargedGaussianAngleProjection,axisRead,eAxis] <;>ring
 have square:frameTwoEval M V V= -(Γ*x^2):=by
   unfold frameTwoEval;rw [cols]
   simp [dotProduct,Fin.sum_univ_four,V,originalSharpExtremeTimelikeLine]
 exact ⟨cols,square,square ▸ neg_neg_of_pos (mul_pos gp (sq_pos_of_pos xp))⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_lapse_scaled_time_line_with_its_genuine_negative_angular_drift_has_exact_negative_square_in_the_full_degenerate_Ernst_model
