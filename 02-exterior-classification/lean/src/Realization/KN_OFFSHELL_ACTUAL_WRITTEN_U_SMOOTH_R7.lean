import TOD2_REALIZATION_KN_OFFSHELL_ACTUAL_WRITTEN_COMPLEX_U_R3
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace EMClassification.KNConverse
open Set Filter Function EMClassification.Tod3.StationaryPrimitive
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem kn_actual_written_U_smooth_positive_radius
    (a:ℝ) (z:SpaceTimeModel) (r0:0<axisRead 1 z) :
    ContDiffAt ℝ ∞ (knWrittenComplexU a) z := by
  let r : SpaceTimeModel→ℝ := axisRead 1
  let x : SpaceTimeModel→ℝ := fun y=>-axisRead 2 y
  let L := fun y=> (r y)^2+a^2*(x y)^2
  let d := fun y=>(L y)⁻¹
  have rc : ContDiff ℝ ∞ r := (axisRead 1).contDiff
  have xc : ContDiff ℝ ∞ x := (axisRead 2).contDiff.neg
  have lc : ContDiff ℝ ∞ L := (rc.pow 2).add (contDiff_const.mul (xc.pow 2))
  have l0 : 0<L z := by unfold L; positivity
  have dc : ContDiffAt ℝ ∞ d z := lc.contDiffAt.inv l0.ne'
  have G₁ : ContDiffAt ℝ ∞ (fun y=>r y*d y) z := rc.contDiffAt.mul dc
  have G₂ : ContDiffAt ℝ ∞ (fun y=> -a*x y*d y) z := ((contDiff_const.mul xc).contDiffAt).mul dc
  let g := fun y=>Complex.ofRealCLM (r y*d y)+Complex.I*Complex.ofRealCLM (-a*x y*d y)
  have G : ContDiffAt ℝ ∞ g z :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp z G₁).add
      (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp z G₂))
  have e : ∀ᶠ y in 𝓝 z,0<r y := rc.continuous.continuousAt.preimage_mem_nhds (Ioi_mem_nhds r0)
  apply G.congr_of_eventuallyEq
  filter_upwards [e] with y hy
  have H := kn_offshell_original_inverse_and_density (r y) a (x y) hy
  rw [kn_actual_written_positive_oriented_U_read]
  apply Complex.ext
  · change (knNormalizedComplexInv (r y) a (x y)).re=
      (((r y*d y:ℝ):ℂ)+Complex.I*((-a*x y*d y:ℝ):ℂ)).re
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,add_zero]
    exact H.1
  · change (knNormalizedComplexInv (r y) a (x y)).im=
      (((r y*d y:ℝ):ℂ)+Complex.I*((-a*x y*d y:ℝ):ℂ)).im
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,one_mul,zero_add]
    exact H.2.1

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_written_U_smooth_positive_radius
