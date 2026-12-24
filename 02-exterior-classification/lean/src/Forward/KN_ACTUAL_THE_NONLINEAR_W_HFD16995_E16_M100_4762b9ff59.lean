import TOD2_FORWARD_KN_ACTUAL_THE_REAL_SMOOTH_NONLINEAR_NORMAL_CHART_OF_THE_ORIGINAL_SPATIAL_METRIC_REBASES_THE_TRUE_HORIZONTAL_FRAME_WITH_EXACT_QUOTIENT_AXES_AND_ITS_GENUINE_VERTICAL_CURVATURE_BRACKET_M99
import TOD4_HORIZONTAL_HODGE_DENSITY_FRAME_R4
namespace EMClassification.Tod3.Recovery
open Tod4 SpinClifford Set Filter Matrix PairedGeometry
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_same_spatial_jacobian_in_the_true_moving_horizontal_normal_chart_pulls_the_actual_Gram_and_shift_and_reads_the_vertical_bracket_as_its_own_densitized_curvature
    (A:Cov2) (e:Ix3→E→E) (C:Ix3→Ix3→E→ℝ) (x T:E) (h Q:SpinRealMatrix) (X:V3)
    (met:∀a b,chartB A x (e a x) (e b x)=h a b)
    (oldX:∀a,chartB A x T (e a x)=(h *ᵥ X) a):
    let J:SpinRealMatrix:=fun a k=>C a k x
    let W:=knActualHorizontalBasisChange e C
    let h':=J.transpose*h*J
    let Q':=J.transpose*Q*J
    let X':=J⁻¹ *ᵥ X
    let ρ:=Real.sqrt h'.det
    let c':=horizontalCurvatureDensityRead ρ Q'
    IsUnit J.det → 0<h'.det → Q.transpose= -Q →
      (∀i j,chartB A x (W i x) (W j x)=h' i j) ∧
      (∀i,chartB A x T (W i x)=(h' *ᵥ X') i) ∧
      ρ • horizontalCurvatureMatrix c'=Q':=by
  intro J W h' Q' X' ρ c' Ju hd sk
  have gram(i j:Ix3):chartB A x (W i x) (W j x)=h' i j:=by
    change chartB A x (∑a:Ix3,C a i x • e a x) (∑b:Ix3,C b j x • e b x)=(J.transpose*h*J) i j
    simp only [map_sum,_root_.sum_apply,map_smul,_root_.smul_apply,smul_eq_mul,met]
    change (∑b:Ix3,C b j x*∑a:Ix3,C a i x*h a b)=∑b:Ix3,(∑a:Ix3,C a i x*h a b)*C b j x
    exact Finset.sum_congr rfl (fun b _=>mul_comm _ _)
  have L:J *ᵥ X'=X:=by
    change J *ᵥ (J⁻¹ *ᵥ X)=X
    rw [mulVec_mulVec,mul_nonsing_inv _ Ju,one_mulVec]
  have shift(i:Ix3):chartB A x T (W i x)=(h' *ᵥ X') i:=by
    change chartB A x T (∑a:Ix3,C a i x • e a x)=((J.transpose*h*J) *ᵥ X') i
    rw [←mulVec_mulVec,←mulVec_mulVec,L]
    calc
      _=∑a:Ix3,C a i x*(h *ᵥ X) a:=by simp only [map_sum,map_smul,smul_eq_mul,oldX]
      _= _:=rfl
  have anti:Q'.transpose= -Q':=by
    change (J.transpose*Q*J).transpose= -(J.transpose*Q*J)
    rw [transpose_mul,transpose_mul,transpose_transpose,sk]
    simp only [Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
  exact ⟨gram,shift,horizontalCurvature_density_read_inverse ρ (Real.sqrt_pos.mpr hd).ne' Q' (fun i j=>congrArg (fun H:SpinRealMatrix=>H j i) anti)⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_spatial_jacobian_in_the_true_moving_horizontal_normal_chart_pulls_the_actual_Gram_and_shift_and_reads_the_vertical_bracket_as_its_own_densitized_curvature
