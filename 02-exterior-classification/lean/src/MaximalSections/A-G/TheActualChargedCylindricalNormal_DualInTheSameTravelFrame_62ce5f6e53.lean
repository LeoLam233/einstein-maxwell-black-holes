import C30RTod5TheActualExtremeEndSwitchUsesItsOwnScaledOriginalCorotatingTimeAndExactlyCancelsBothRealAngularDriftsR3
import TOD4_DEGENERATE_END_ACTUAL_NH_NORMALIZED_PULLBACK_R3
import C30RTod5TheExactTransverseMixedRindlerModelOfAnActualPositiveScreenHasItsPhysicalNegativeDeterminantAndAbsoluteInverseClock

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap Matrix
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
local notation "e₀" => (((1:ℝ),0):Ω)
local notation "e₁" => (((0:ℝ),1):Ω)

def c30rTod5NormalizedOriginalExtremeCapFourMatrix (Γ:ℝ)(γ:Ω→L[ℝ]Ω→L[ℝ]ℝ):C30RTod5AnnulusTensor:=
  !![-Γ,0,0,0;0,Γ,0,0;0,0,γ e₀ e₀,γ e₀ e₁;0,0,γ e₁ e₀,γ e₁ e₁]

/-- The actual charge-screen model on a normalized physical ratio
one. The true angular correction cancels its own drift, while the
original choice of sign of time cannot alter the resulting Gram. -/
theorem c30rTod5_the_actual_normalized_extreme_writers_own_corotating_model_pays_its_exact_compensated_time_and_spatial_pair
    (Γ σ:ℝ)(sign:σ^2=1)(γ:Ω→L[ℝ]Ω→L[ℝ]ℝ)(W:Ω)(u v:ℝ×ℝ×Ω):
    let K(w:ℝ×ℝ×Ω):ℝ×ℝ×Ω:=(σ*w.1,w.2.1,w.2.2-(σ*w.1) • W)
    actualNHDegenerateStaticTimeModel γ Γ 1 W (K u) (K v)=
      Γ*(-u.1*v.1+u.2.1*v.2.1)+γ u.2.2 v.2.2:=by
  intro K
  change Γ*(-1^2*(σ*u.1)*(σ*v.1)+u.2.1*v.2.1/1^2)+
      γ (u.2.2-(σ*u.1) • W+(1*(σ*u.1)) • W)
        (v.2.2-(σ*v.1) • W+(1*(σ*v.1)) • W)=_
  have H:σ*u.1*(σ*v.1)=u.1*v.1:=by
    calc _=σ^2*(u.1*v.1):=by ring
         _=_:=by rw [sign,one_mul]
  simp only [one_mul,sub_add_cancel,one_pow,div_one,neg_mul,mul_assoc]
  linear_combination -Γ * H

/-- The same cap matrix is invertible Lorentzian with its genuine
negative inverse clock; no replacement angular metric is introduced. -/
theorem c30rTod5_the_actual_compensated_cylinder_has_its_true_negative_determinant_and_exact_inverse_clock
    (Γ:ℝ)(gp:0<Γ)(γ:Ω→L[ℝ]Ω→L[ℝ]ℝ)(sym:∀u v,γ u v=γ v u)(pos:∀u,u≠0→0<γ u u):
    let G:=c30rTod5NormalizedOriginalExtremeCapFourMatrix Γ γ
    G.det<0 ∧ (G⁻¹) 0 0= -Γ⁻¹ :=by
  intro G
  let d:=γ e₀ e₀*γ e₁ e₁-γ e₀ e₁*γ e₁ e₀
  have dp:0<d:=c30rTod5_the_actual_positive_angular_screen_has_its_true_nonzero_two_by_two_determinant γ sym pos
  let h:Matrix Ix3 Ix3 ℝ:=actualFillingAdaptedSpatialMetric G
  have hread:h=!![Γ,0,0;0,γ e₀ e₀,γ e₀ e₁;0,γ e₁ e₀,γ e₁ e₁]:=by
    ext i j;fin_cases i <;> fin_cases j <;> rfl
  have hd:h.det=Γ*d:=by rw [hread,Matrix.det_fin_three];simp [d];ring
  have dg:G.det= -Γ^2*d:=by
    rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
    have h00:G.submatrix Fin.succ (Fin.succAbove (0:Ix4))=h:=by
      ext i j;fin_cases i <;> fin_cases j <;> rfl
    simp only [h00,hd]
    change (-1:ℝ)^0*(-Γ)*(Γ*d)+(-1:ℝ)^1*0*_+(-1:ℝ)^2*0*_+(-1:ℝ)^3*0*_=-Γ^2*d
    ring
  have gn:G.det<0:=by rw [dg];exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos gp)) dp
  have hI:=actualFilling_adapted_spatial_det_same_pressure G (isUnit_iff_ne_zero.mpr gn.ne)
  change h.det=(G⁻¹) 0 0*G.det at hI
  refine ⟨gn,?_⟩
  apply mul_right_cancel₀ gn.ne
  rw [←hI,hd,dg]
  field_simp [gp.ne'] <;> ring
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_normalized_extreme_writers_own_corotating_model_pays_its_exact_compensated_time_and_spatial_pair
#print axioms EMClassification.Tod4.c30rTod5_the_actual_compensated_cylinder_has_its_true_negative_determinant_and_exact_inverse_clock
