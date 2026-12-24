import TOD2_REALIZATION_KN_OFFSHELL_COMPLEX_ROOT_DATA_R3
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! The derivatives consumed by the actual written potential jet.
Complex inversion is differentiated on ℂ and then restricted to
the exact real radial and angular coordinate directions. -/
namespace EMClassification.KNConverse
noncomputable section
set_option autoImplicit false

theorem kn_original_complex_inverse_real_line
    (z:ℝ→ℂ) (t:ℝ) (D:ℂ) (hz:z t≠0) (H:HasDerivAt z D t) :
    HasDerivAt (fun u=>(z u)⁻¹) (-((z t)⁻¹)^2*D) t := by
  have Ci := (hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ
  have J := Ci.comp_hasDerivAt t H
  apply J.congr_deriv
  change D * (-(z t ^ 2)⁻¹) = -((z t)⁻¹)^2*D
  rw [inv_pow]
  ring

theorem kn_original_complexU_has_both_true_partials (r a x:ℝ) (r0:0<r) :
    HasDerivAt (fun y=>knNormalizedComplexInv y a x) (-(knNormalizedComplexInv r a x)^2) r ∧
    HasDerivAt (fun y=>knNormalizedComplexInv r a y)
      (-(knNormalizedComplexInv r a x)^2*(Complex.I*(a:ℂ))) x := by
  have zne : (r:ℂ)+Complex.I*(a:ℂ)*(x:ℂ)≠0 := by
    intro e
    have er := congrArg Complex.re e
    simp [Complex.mul_re] at er
    exact r0.ne' er
  have cast (t:ℝ) : HasDerivAt (fun y:ℝ=>(y:ℂ)) (1:ℂ) t := by
    have H := (Complex.ofRealCLM.hasFDerivAt (x:=t)).hasDerivAt
    exact H
  have dR : HasDerivAt (fun t:ℝ=>(t:ℂ)+Complex.I*(a:ℂ)*(x:ℂ)) (1:ℂ) r :=
    (cast r).add_const _
  have dX : HasDerivAt (fun t:ℝ=>(r:ℂ)+Complex.I*(a:ℂ)*(t:ℂ)) (Complex.I*(a:ℂ)) x := by
    simpa only [mul_one] using ((cast x).const_mul (Complex.I*(a:ℂ))).const_add (r:ℂ)
  exact ⟨by simpa only [knNormalizedComplexInv,mul_one] using
    kn_original_complex_inverse_real_line _ r _ zne dR,
    kn_original_complex_inverse_real_line _ x _ zne dX⟩

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_original_complex_inverse_real_line
#print axioms EMClassification.KNConverse.kn_original_complexU_has_both_true_partials
