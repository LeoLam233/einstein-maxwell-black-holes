import C30RTod5OneCompactTrueScaledEndModelPaysTheSamePhysicalAnnularClockThroughEveryOriginalCutoffR2
import C30RTod5TheRealBalancedRindlerClockCancelsItsOwnStationaryAngularVelocityAndRetainsTheExactPhysicalRadialLegInTheTravelFrameR3

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap Matrix
open Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped BigOperators
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "e₀" => (((1:ℝ),0):Ω)
local notation "e₁" => (((0:ℝ),1):Ω)

def c30rTod5NormalizedMixedRindlerFourMatrix (κ:ℝ)(γ:Ω→L[ℝ]Ω→L[ℝ]ℝ):C30RTod5AnnulusTensor:=
  !![-κ^2, 0, 0, 0; 0, 1, 0, 0; 0, 0, γ e₀ e₀, γ e₀ e₁; 0, 0, γ e₁ e₀, γ e₁ e₁]

theorem c30rTod5_the_actual_positive_angular_screen_has_its_true_nonzero_two_by_two_determinant
    (γ:Ω→L[ℝ]Ω→L[ℝ]ℝ)(sym:∀u v,γ u v=γ v u)(pos:∀u,u≠0→0<γ u u):
    0<γ e₀ e₀*γ e₁ e₁-γ e₀ e₁*γ e₁ e₀:=by
  let a:=γ e₀ e₀
  let b:=γ e₀ e₁
  let d:=γ e₁ e₁
  have ap:0<a:=pos e₀ (by simp)
  have xy:γ e₁ e₀=b:=sym _ _
  let z:Ω:=(-(b/a),1)
  have zn:z≠0:=by
    intro h
    have s:(1:ℝ)=0:=congrArg Prod.snd h
    exact one_ne_zero s
  have zLift:z=(-(b/a):ℝ) • e₀+e₁:=by ext <;> simp [z]
  have value:γ z z=(-(b/a))^2*a+2*(-(b/a))*b+d:=by
    rw [zLift]
    simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul,xy,a,b,d]
    ring
  have q:=pos z zn
  rw [value] at q
  have q₀:0<a*((-(b/a))^2*a+2*(-(b/a))*b+d):=mul_pos ap q
  have E:a*((-(b/a))^2*a+2*(-(b/a))*b+d)=a*d-b*b:=by
    field_simp [ap.ne']
    <;> ring
  rw [E] at q₀
  change 0<a*d-b*γ e₁ e₀
  rw [xy]
  exact q₀

theorem c30rTod5_the_native_rindler_coframe_limit_has_negative_determinant_and_its_literal_inverse_clock
    (κ:ℝ)(kp:0<κ)(γ:Ω→L[ℝ]Ω→L[ℝ]ℝ)(sym:∀u v,γ u v=γ v u)(pos:∀u,u≠0→0<γ u u):
    let G:=c30rTod5NormalizedMixedRindlerFourMatrix κ γ
    let d:=γ e₀ e₀*γ e₁ e₁-γ e₀ e₁*γ e₁ e₀
    G.det= -κ^2*d ∧ G.det<0 ∧ (G⁻¹) 0 0= -(κ^2)⁻¹:=by
  intro G d
  have dp:0<d:=c30rTod5_the_actual_positive_angular_screen_has_its_true_nonzero_two_by_two_determinant γ sym pos
  let h:Matrix Ix3 Ix3 ℝ:=actualFillingAdaptedSpatialMetric G
  have hread:h=!![1,0,0;0,γ e₀ e₀,γ e₀ e₁;0,γ e₁ e₀,γ e₁ e₁]:=by
    ext i j;fin_cases i <;> fin_cases j <;> rfl
  have dh:h.det=d:=by rw [hread,Matrix.det_fin_three];simp [d]
  have dg:G.det= -κ^2*d:=by
    rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
    have h00:G.submatrix Fin.succ (Fin.succAbove (0:Ix4))=h:=by
      ext i j;fin_cases i <;> fin_cases j <;> rfl
    simp only [h00,dh]
    change (-1:ℝ)^0*(-κ^2)*d+(-1:ℝ)^1*0*_+(-1:ℝ)^2*0*_+(-1:ℝ)^3*0*_=-κ^2*d
    ring
  have Gneg:G.det<0:=by rw [dg];exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos kp)) dp
  have hI:=actualFilling_adapted_spatial_det_same_pressure G (isUnit_iff_ne_zero.mpr Gneg.ne)
  change h.det=(G⁻¹) 0 0*G.det at hI
  rw [dh,dg] at hI
  refine ⟨dg,Gneg,?_⟩
  apply mul_right_cancel₀ (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ kp.ne')) dp.ne')
  rw [←hI]
  field_simp [kp.ne']
  <;> ring
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_native_rindler_coframe_limit_has_negative_determinant_and_its_literal_inverse_clock
