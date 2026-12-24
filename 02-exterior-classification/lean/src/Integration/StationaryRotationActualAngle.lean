import integration_tod3.StationaryRotationCoefficients
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Actual parameter derivatives attached to the exact §5
coefficient identities. There is no division by sin θ. -/
namespace EMClassification.Tod3.StationaryTransform
open Filter
open scoped Topology
noncomputable section

def cosAngle (t : ℝ) : ℂ := (Real.cos t : ℂ)
def sinAngle (t : ℝ) : ℂ := (Real.sin t : ℂ)
def chiAngle (U : ℂ) (t : ℝ) : ℂ := denominator U (cosAngle t)
def cAngle (H : ℂ) (t : ℝ) : ℂ := (cosAngle t-1)*H/2
def gAngle (U H : ℂ) (t : ℝ) : ℂ := rotatedG U (cosAngle t) H

theorem actual_cosAngle_derivative (t : ℝ) : HasDerivAt cosAngle (-sinAngle t) t := by
  have h : HasDerivAt (fun y=>(Real.cos y:ℂ)) (((-Real.sin t):ℝ):ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_cos t)
  rw [Complex.ofReal_neg] at h
  exact h

theorem actual_sinAngle_derivative (t : ℝ) : HasDerivAt sinAngle (cosAngle t) t :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_sin t)

theorem actual_chiAngle_derivative (U : ℂ) (t : ℝ) :
    HasDerivAt (chiAngle U) (-sinAngle t*(1-U)) t := by
  have H : HasDerivAt (fun y=>U+cosAngle y*(1-U)) (0+-sinAngle t*(1-U)) t :=
    (hasDerivAt_const t U).add ((actual_cosAngle_derivative t).mul_const (1-U))
  change HasDerivAt (fun y=>U+cosAngle y*(1-U)) _ t
  simpa only [zero_add] using H

theorem actual_cAngle_derivative (H : ℂ) (t : ℝ) :
    HasDerivAt (cAngle H) (-sinAngle t*H/2) t :=
  (((actual_cosAngle_derivative t).sub_const 1).mul_const H).div_const 2

theorem actual_gAngle_derivative (U H : ℂ) (t : ℝ) (hχ : chiAngle U t≠0) :
    HasDerivAt (gAngle U H) (-sinAngle t*H/(2*(chiAngle U t)^2)) t := by
  have h := (actual_cAngle_derivative H t).fun_div (actual_chiAngle_derivative U t) hχ
  have e : (fun y=>cAngle H y/chiAngle U y)=gAngle U H := by
    funext y
    unfold cAngle chiAngle gAngle rotatedG
    rw [div_div]
  have c := exact_auxiliary_dotG U (cosAngle t) (sinAngle t) H hχ
  change ((-sinAngle t*H/2)*chiAngle U t-cAngle H t*(-sinAngle t*(1-U)))/(chiAngle U t)^2 = _ at c
  rwa [e,c] at h

theorem actual_zFirst_angle_derivative (U H F Φ : ℂ) (t : ℝ) (hχ : chiAngle U t≠0) :
    HasDerivAt (fun y=>F-Φ*gAngle U H y)
      ((sinAngle t*Φ/chiAngle U t)*H/(2*chiAngle U t)) t := by
  have h0 : HasDerivAt (fun _ : ℝ=>F) 0 t := hasDerivAt_const t _
  have h1 : HasDerivAt (fun _ : ℝ=>Φ) 0 t := hasDerivAt_const t _
  have h : HasDerivAt (fun y=>F-Φ*gAngle U H y)
      (0-(0*gAngle U H t+Φ*(-sinAngle t*H/(2*(chiAngle U t)^2)))) t :=
    h0.sub (h1.mul (actual_gAngle_derivative U H t hχ))
  have eq : (0-(0*gAngle U H t+Φ*(-sinAngle t*H/(2*(chiAngle U t)^2)))) =
    ((sinAngle t*Φ/chiAngle U t)*H/(2*chiAngle U t)) := by
      field_simp [hχ]
      ring
  rwa [eq] at h

theorem actual_zSecond_angle_derivative (U H : ℂ) (t : ℝ) (hχ : chiAngle U t≠0) :
    HasDerivAt (fun y=>secondZ U (cosAngle y) (sinAngle y) H)
      ((1-(1+cosAngle t)/chiAngle U t)*H/(2*chiAngle U t)) t := by
  have hc : ContinuousAt (chiAngle U) t := (actual_chiAngle_derivative U t).continuousAt
  have e : (fun y=>-sinAngle y*H/(2*chiAngle U y)) =ᶠ[𝓝 t]
      (fun y=>secondZ U (cosAngle y) (sinAngle y) H) := by
    filter_upwards [hc.eventually (isOpen_compl_singleton.mem_nhds hχ)] with y hy
    exact (exact_auxiliary_secondZ U (cosAngle y) (sinAngle y) H hy).symm
  have hc2 : HasDerivAt (fun y=>2*chiAngle U y) (2*(-sinAngle t*(1-U))) t :=
    (actual_chiAngle_derivative U t).const_mul 2
  have hi : (2:ℂ)*chiAngle U t≠0 := mul_ne_zero (by norm_num) hχ
  have h := ((actual_sinAngle_derivative t).neg.mul_const H).fun_div hc2 hi
  change HasDerivAt (fun y=>-sinAngle y*H/(2*chiAngle U y))
      (((-cosAngle t*H)*(2*chiAngle U t)-(-sinAngle t*H)*(2*(-sinAngle t*(1-U))))/
        (2*chiAngle U t)^2) t at h
  have hcirc : (sinAngle t)^2+(cosAngle t)^2=1 := by
    unfold sinAngle cosAngle
    exact_mod_cast Real.sin_sq_add_cos_sq t
  have hcoeff :
      (((-cosAngle t*H)*(2*chiAngle U t)-(-sinAngle t*H)*(2*(-sinAngle t*(1-U))))/
        (2*chiAngle U t)^2) =
      ((1-(1+cosAngle t)/chiAngle U t)*H/(2*chiAngle U t)) := by
    trans (-cosAngle t*H*chiAngle U t-(-sinAngle t*H)*(-sinAngle t*(1-U)))/
      (2*(chiAngle U t)^2)
    · field_simp [hχ]
    · exact exact_auxiliary_dot_secondZ U (cosAngle t) (sinAngle t) H hχ hcirc
  rw [hcoeff] at h
  exact h.congr_of_eventuallyEq e.symm

#print axioms actual_cosAngle_derivative
#print axioms actual_gAngle_derivative
#print axioms actual_zFirst_angle_derivative
#print axioms actual_zSecond_angle_derivative
end
end EMClassification.Tod3.StationaryTransform

