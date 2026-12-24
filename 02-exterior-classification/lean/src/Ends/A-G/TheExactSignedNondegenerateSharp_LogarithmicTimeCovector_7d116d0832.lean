import C30RTod5TheSameOriginalPositiveAngularMetricKeepsItsSharpProjectiveEndScreenAndTheIdenticalNormalAndDriftColumnsR3
import C30RTod5TheExactTransverseMixedRindlerModelOfAnActualPositiveScreenHasItsPhysicalNegativeDeterminantAndAbsoluteInverseClock
import TOD4_HORIZONTAL_SHARP_INVERSE_R3
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Tod4 Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "u₀" => (((1:ℝ),0):Ω)
local notation "u₁" => (((0:ℝ),1):Ω)

def originalCanonicalSharpNullScreenMatrix (m:ℝ)(G:Ω→L[ℝ]Ω→L[ℝ]ℝ):Matrix Ix4 Ix4 ℝ :=
  !![0,m,0,0; m,0,0,0; 0,0,G u₀ u₀,G u₀ u₁; 0,0,G u₁ u₀,G u₁ u₁]

def originalCanonicalSharpLogCovector (p q:ℝ):Ix4→ℝ := ![p,-q,0,0]

theorem the_actual_rank_one_non_degenerate_normal_model_has_its_true_nonsingular_angular_block_and_the_exact_negative_logarithmic_inverse_for_every_deformation_parameter
    (γ:Ω→L[ℝ]Ω→L[ℝ]ℝ)(Y:Ω)(sym:∀u v,γ u v=γ v u)(pos:∀u,u≠0→0<γ u u)
    (l L m p q:ℝ)(hl:0≤l)(hL:0<L)(hm:0<m)(hp:0<p)(hq:0<q):
    let G:=L • c30rTod5NativeSharpEndScreen γ Y l
    let M:=originalCanonicalSharpNullScreenMatrix m G
    let a:=originalCanonicalSharpLogCovector p q
    M.det<0 ∧ a ⬝ᵥ (M⁻¹ *ᵥ a)=-(2*p*q/m) ∧ a ⬝ᵥ (M⁻¹ *ᵥ a)<0:=by
  intro G M a
  obtain ⟨_,sy,_,po⟩:=c30rTod5_the_original_positive_screen_pays_its_strict_projective_lower_bound_and_its_actual_symmetry γ sym pos Y l hl
  have symmetric(u v:Ω):G u v=G v u:=by
    change L*(c30rTod5NativeSharpEndScreen γ Y l) u v=L*(c30rTod5NativeSharpEndScreen γ Y l) v u
    rw [sy u v]
  have positive(u:Ω)(hu:u≠0):0<G u u:=mul_pos hL (po u hu)
  let b:=G u₀ u₀*G u₁ u₁-G u₀ u₁*G u₁ u₀
  have bp:0<b:=c30rTod5_the_actual_positive_angular_screen_has_its_true_nonzero_two_by_two_determinant G symmetric positive
  have minor:M.submatrix Fin.succ (Fin.succAbove (1:Ix4))=
      !![m,0,0;0,G u₀ u₀,G u₀ u₁;0,G u₁ u₀,G u₁ u₁]:=by
    ext i j;fin_cases i <;> fin_cases j <;>rfl
  have hminor:(M.submatrix Fin.succ (Fin.succAbove (1:Ix4))).det=m*b:=by
    rw [minor,Matrix.det_fin_three]
    simp [b];ring
  have determinant:M.det= -(m^2)*b:=by
    rw [Matrix.det_succ_row_zero,Fin.sum_univ_four,hminor]
    change (-1:ℝ)^0*0*_+(-1:ℝ)^1*m*(m*b)+(-1:ℝ)^2*0*_+(-1:ℝ)^3*0*_ = _
    ring
  have neg:M.det<0:=determinant ▸ mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hm)) bp
  let v:Ix4→ℝ:= ![-q/m,p/m,0,0]
  have Mv:M *ᵥ v=a:=by
    funext i;fin_cases i <;>simp [M,v,a,originalCanonicalSharpNullScreenMatrix,originalCanonicalSharpLogCovector,Matrix.mulVec,dotProduct,Fin.sum_univ_four,hm.ne'] <;>field_simp [hm.ne'] <;>ring
  have iv:=congrArg (fun w:Ix4→ℝ=>M⁻¹ *ᵥ w) Mv
  change M⁻¹ *ᵥ (M *ᵥ v)=M⁻¹ *ᵥ a at iv
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr neg.ne),Matrix.one_mulVec] at iv
  have ab:a ⬝ᵥ (M⁻¹ *ᵥ a)= -(2*p*q/m):=by
    rw [←iv];simp [a,v,originalCanonicalSharpLogCovector,dotProduct,Fin.sum_univ_four];ring
  exact ⟨neg,ab,ab ▸ neg_neg_of_pos (by positivity)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_rank_one_non_degenerate_normal_model_has_its_true_nonsingular_angular_block_and_the_exact_negative_logarithmic_inverse_for_every_deformation_parameter
