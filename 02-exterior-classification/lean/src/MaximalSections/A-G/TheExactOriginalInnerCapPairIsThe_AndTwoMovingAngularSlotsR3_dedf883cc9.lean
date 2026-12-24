import C30RTod5EachGenuinelyChosenRoundedPowerHeightKeepsBothActualCurvatureSignsInEveryOriginalPureCapRoomR2
import C30RTod5EachTrueNativeAngularIsometryPaysTheActualDensitizedDivergenceAndScalarDriftOfItsOwnInstalledCapR6

import C30RTod5TheOneCofinalCompactDoubleCarriesItsActualHarmonicRindlerAndExtremeCapsInTheirOriginalAnglesAndTrueRadialUnitsR6

namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
local notation "Ang" => ℝ×ℝ
local notation "Form" => Ang→L[ℝ]Ang→L[ℝ]ℝ

private theorem c30rTod5_angular_legs_original_two_by_two_exact
    (g:Form)(sym:∀u v,g u v=g v u)(u v:Ang):
    g u v=g (1,0) (1,0)*u.1*v.1+g (1,0) (0,1)*u.1*v.2+
      g (1,0) (0,1)*u.2*v.1+g (0,1) (0,1)*u.2*v.2:=by
  let E:Ang:=(1,0)
  let F:Ang:=(0,1)
  have expo (x:Ang):x=x.1 • E+x.2 • F:=by ext <;> simp [E,F,Prod.smul_mk]
  change g u v=g E E*u.1*v.1+g E F*u.1*v.2+g E F*u.2*v.1+g F F*u.2*v.2
  conv_lhs => rw [expo u,expo v]
  simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul,sym F E]
  ring

theorem c30rTod5_the_true_positive_angular_bilinear_form_pays_its_own_two_axis_determinant
    (g:Form)(sym:∀u v,g u v=g v u)(pos:∀u:Ang,u≠0→0<g u u) :
    0<(c30rTod5WrittenSymmetricPlaneGram (fun _=>g) (0,0)).det:=by
  let a:ℝ:=g (1,0) (1,0)
  let b:ℝ:=g (1,0) (0,1)
  let c:ℝ:=g (0,1) (0,1)
  have ap:0<a:=pos (1,0) (by simp)
  let v:Ang:=(-b/a,1)
  have vp:0<g v v:=pos v (by simp [v])
  rw [c30rTod5_angular_legs_original_two_by_two_exact g sym] at vp
  change 0<a*(-b/a)*(-b/a)+b*(-b/a)*1+b*1*(-b/a)+c*1*1 at vp
  have eq:a*(-b/a)*(-b/a)+b*(-b/a)*1+b*1*(-b/a)+c*1*1=(a*c-b^2)/a:=by
    field_simp [ap.ne']
    ring
  rw [eq] at vp
  have hn:0<a*c-b^2:=by
    calc
      0<((a*c-b^2)/a)*a:=mul_pos vp ap
      _=a*c-b^2:=div_mul_cancel₀ _ ap.ne'
  rw [Matrix.det_fin_two]
  change 0<a*c-b*b
  simpa only [pow_two] using hn

def c30rTod5CapOriginalFourLeg (v:SpaceTimeModel):ℝ×ℝ×Ang:=
    (v 0,v 1,v 2,v 3)

private def c30rTod5OneCapTwoNormalBlock(a r:ℝ)(g:Matrix (Fin 2) (Fin 2) ℝ):Matrix Ix4 Ix4 ℝ:=
    !![-a,0,0,0;0,r,0,0;0,0,g 0 0,g 0 1;0,0,g 1 0,g 1 1]

private theorem c30rTod5_the_true_cap_written_shear_preserves_both_normal_legs_and_puts_the_drift_only_in_its_own_screen
    (a r:ℝ)(g:Form)(sym:∀u v,g u v=g v u)(Y:Ang)(u v:SpaceTimeModel):
    let J:=c30rTod5RindlerStationaryShear (c30rTod5DegenerateAngleSlots Y)
    let B:=c30rTod5OneCapTwoNormalBlock a r (c30rTod5WrittenSymmetricPlaneGram (fun _=>g) (0,0))
    actualFillingPair4 (J.transpose*B*J) u v=
      c30rTod5StationaryPhysicalCappedTube a r g Y (c30rTod5CapOriginalFourLeg u) (c30rTod5CapOriginalFourLeg v):=by
  intro J B
  unfold c30rTod5StationaryPhysicalCappedTube
  rw [c30rTod5_angular_legs_original_two_by_two_exact g sym]
  simp [J,B,c30rTod5OneCapTwoNormalBlock,actualFillingPair4,c30rTod5CapOriginalFourLeg,
    c30rTod5RindlerStationaryShear,c30rTod5DegenerateAngleSlots,c30rTod5WrittenSymmetricPlaneGram,
    Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_four,Prod.smul_mk] <;> ring

/-- The pure cap calculation writes the same four tangent slots as
its actual stationary normal model. No angular drift is discarded and
no normal radius is substituted for the signed radial differential. -/
theorem c30rTod5_the_original_fully_read_signed_cap_pairs_are_literally_the_genuine_rindler_and_degenerate_stationary_matrices
    (Γ r κ:ℝ)(g:Form)(sym:∀u v,g u v=g v u)(Y W:Ang)(u v:SpaceTimeModel):
    let γ:=c30rTod5WrittenSymmetricPlaneGram (fun _=>g) (0,0)
    actualFillingPair4 (c30rTod5RindlerStationaryPhysicalMatrix Γ (κ*r) γ
      (c30rTod5DegenerateAngleSlots Y)) u v=
      c30rTod5StationaryPhysicalCappedTube (Γ*(κ*r)^2) Γ g Y
        (c30rTod5CapOriginalFourLeg u) (c30rTod5CapOriginalFourLeg v) ∧
    actualFillingPair4 (c30rTod5DegenerateStationaryPhysicalMatrix Γ r γ
      (c30rTod5DegenerateAngleSlots W) (c30rTod5DegenerateAngleSlots Y)) u v=
      c30rTod5StationaryPhysicalCappedTube (Γ*r^2) (Γ/r^2) g (Y+r • W)
        (c30rTod5CapOriginalFourLeg u) (c30rTod5CapOriginalFourLeg v):=by
  intro γ
  refine ⟨c30rTod5_the_true_cap_written_shear_preserves_both_normal_legs_and_puts_the_drift_only_in_its_own_screen
      (Γ*(κ*r)^2) Γ g sym Y u v,?_⟩
  have E:c30rTod5DegenerateStationaryShear r (c30rTod5DegenerateAngleSlots W) (c30rTod5DegenerateAngleSlots Y)=
    c30rTod5RindlerStationaryShear (c30rTod5DegenerateAngleSlots (Y+r • W)):=by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [c30rTod5DegenerateStationaryShear,c30rTod5RindlerStationaryShear,c30rTod5DegenerateAngleSlots,
        Prod.smul_mk] <;> ring
  unfold c30rTod5DegenerateStationaryPhysicalMatrix
  dsimp only
  rw [E]
  exact c30rTod5_the_true_cap_written_shear_preserves_both_normal_legs_and_puts_the_drift_only_in_its_own_screen 
      (Γ*r^2) (Γ/r^2) g sym (Y+r • W) u v

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_positive_angular_bilinear_form_pays_its_own_two_axis_determinant
#print axioms EMClassification.Tod4.c30rTod5_the_original_fully_read_signed_cap_pairs_are_literally_the_genuine_rindler_and_degenerate_stationary_matrices
