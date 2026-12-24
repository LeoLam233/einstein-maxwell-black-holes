import C30RSeatEndsTheActualRankOneSharpScreenHasExactlyItsOriginalAngularAreaTimesTheCanonicalDilatonDividedByTheSameStationaryDenominatorR2
import C30RSeatEndsTheExactLocalStationaryADMNonlinearSwitchRecoversAnySymmetricTemporalPhysicalModelOnTheDiagonalWithoutAssumingThatTheExteriorCoreHasAlreadyBeenFilled
namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix Tod4 Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance
open scoped BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
local notation "Ang" => (ℝ×ℝ)
local notation "u₀" => (((1:ℝ),0):Ang)
local notation "u₁" => (((0:ℝ),1):Ang)
def actualUnequalRindlerStaticFourGram (L μ ν κ r:ℝ)(G:Ang→L[ℝ]Ang→L[ℝ]ℝ):Matrix Ix4 Ix4 ℝ:=
  !![-(L*μ*ν*κ^2*r^2),0,0,0;0,L*μ*ν,0,0;0,0,G u₀ u₀,G u₀ u₁;0,0,G u₁ u₀,G u₁ u₁]

/-- Unaltered ratio constants from both genuine null coordinates are retained
in the determinant and in the inverse physical clock; no normalization μν=1. -/
theorem the_static_true_two_normal_rindler_barrier_matrix_owns_its_uniformly_temporal_signature_and_its_exact_inverse_clock_for_its_own_unequal_normal_ratios
 (γ:Ang→L[ℝ]Ang→L[ℝ]ℝ)(V:Ang)(sym:∀u v,γ u v=γ v u)(pos:∀u,u≠0→0<γ u u)
 (l L μ ν κ r:ℝ)(hl:0≤l)(hL:0<L)(hm:0<μ)(hn:0<ν)(hk:0<κ)(hr:0<r):
 let G:=L • c30rTod5NativeSharpEndScreen γ V l
 let α:=L*μ*ν
 let M:=actualUnequalRindlerStaticFourGram L μ ν κ r G
 let d:=G u₀ u₀*G u₁ u₁-G u₀ u₁*G u₁ u₀
 M.transpose=M ∧ M.det= -(α^2*κ^2*r^2*d) ∧ (M⁻¹) 0 0= -(α*κ^2*r^2)⁻¹ ∧
 M∈genuineTemporalTerminalMatrixRoom:=by
 intro G α M d
 obtain ⟨_,sy,_,po⟩:=c30rTod5_the_original_positive_screen_pays_its_strict_projective_lower_bound_and_its_actual_symmetry γ sym pos V l hl
 have sG(u v:Ang):G u v=G v u:=by
   change L*(c30rTod5NativeSharpEndScreen γ V l) u v=L*(c30rTod5NativeSharpEndScreen γ V l) v u
   rw [sy]
 have pG(u:Ang)(hu:u≠0):0<G u u:=mul_pos hL (po u hu)
 have dp:0<d:=c30rTod5_the_actual_positive_angular_screen_has_its_true_nonzero_two_by_two_determinant G sG pG
 have ap:0<α:=mul_pos (mul_pos hL hm) hn
 have ms:M.transpose=M:=by ext i j;fin_cases i <;>fin_cases j <;>first | rfl | exact sG _ _
 let B:=actualFillingAdaptedSpatialMetric M
 have bread:B=!![α,0,0;0,G u₀ u₀,G u₀ u₁;0,G u₁ u₀,G u₁ u₁]:=by
   ext i j;fin_cases i <;>fin_cases j <;> rfl
 have db:B.det=α*d:=by rw [bread,Matrix.det_fin_three];simp [d];ring
 have det:M.det= -(α^2*κ^2*r^2*d):=by
   rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
   have m00:M.submatrix Fin.succ (Fin.succAbove (0:Ix4))=B:=by ext i j;fin_cases i <;>fin_cases j <;>rfl
   rw [m00,db]
   change (-1:ℝ)^0*(-(α*κ^2*r^2))*(α*d)+(-1:ℝ)^1*0*_+(-1:ℝ)^2*0*_+(-1:ℝ)^3*0*_=_
   ring
 have dn:M.det<0:=by rw [det];exact neg_neg_of_pos (by positivity)
 have hI:=actualFilling_adapted_spatial_det_same_pressure M (isUnit_iff_ne_zero.mpr dn.ne)
 change B.det=(M⁻¹) 0 0*M.det at hI
 rw [db,det] at hI
 have inv:(M⁻¹) 0 0= -(α*κ^2*r^2)⁻¹:=by
   apply mul_right_cancel₀ (neg_ne_zero.mpr (show α^2*κ^2*r^2*d≠0 by positivity))
   rw [←hI]
   field_simp [ap.ne',hk.ne',hr.ne'] <;> ring
 exact ⟨ms,det,inv,dn,inv ▸ neg_neg_of_pos (inv_pos.mpr (by positivity))⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_static_true_two_normal_rindler_barrier_matrix_owns_its_uniformly_temporal_signature_and_its_exact_inverse_clock_for_its_own_unequal_normal_ratios
