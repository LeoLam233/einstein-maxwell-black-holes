import integration_tod3.StationaryZetaSource
import integration_tod3.StationaryStressActualDerivative
import integration_tod3.StationaryRotationActualAngle

/-! Actual angle variation of dw=2D Re G in the same chart.
The minus σdw and the source contraction D dσ are read from
this single field family. -/
namespace EMClassification.Tod3.StationaryTransform
open Filter
open scoped Topology BigOperators
noncomputable section

theorem actual_angular_theta_source
    (D dw : ℝ→ℝ) (G : ℝ→ℂ) (θ Ddot dwdot : ℝ) (Gdot : ℂ)
    (hD0 : D θ≠0)
    (hd : HasDerivAt D Ddot θ) (hw : HasDerivAt dw dwdot θ) (hg : HasDerivAt G Gdot θ)
    (read : dw=ᶠ[𝓝 θ] (fun t=>2*D t*(G t).re)) :
    dwdot-(Ddot/D θ)*dw θ=2*D θ*Gdot.re := by
  have hr : HasDerivAt (fun t=>(G t).re) Gdot.re θ := actual_real_deriv_projection G θ Gdot hg
  have ha : HasDerivAt (fun t=>2*D t) (2*Ddot) θ := hd.const_mul 2
  have h : HasDerivAt (fun t=>2*D t*(G t).re)
      (2*Ddot*(G θ).re+2*D θ*Gdot.re) θ := ha.mul hr
  have pred : dwdot=2*Ddot*(G θ).re+2*D θ*Gdot.re :=
    hw.unique (h.congr_of_eventuallyEq read)
  rw [pred,read.self_of_nhds]
  field_simp
  ring

theorem actual_angular_theta_normalized_contraction
    (D Ddot σ : SpaceTimeModel→ℂ) (Q Qdot : Two) (T : One)
    (x : SpaceTimeModel) (hD : DifferentiableAt ℝ D x)
    (hσ : DifferentiableAt ℝ σ x)
    (dRatio : Ddot=ᶠ[𝓝 x] (fun y=>σ y*D y))
    (hQ : iTwo T Q=chartPotentialOne D x)
    (hQdot : iTwo T Qdot=chartPotentialOne Ddot x) (i : Ix) :
    iTwo T (fun a b=>Qdot a b-σ x*Q a b) i=D x*chartPotentialOne σ x i := by
  have h : iTwo T (fun a b=>Qdot a b-σ x*Q a b) i=
      iTwo T Qdot i-σ x*iTwo T Q i := by
    unfold iTwo
    simp only [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro a _
    ring
  rw [h,hQ,hQdot]
  unfold chartPotentialOne
  have hE : dSlot Ddot x i=dSlot (fun y=>σ y*D y) x i := by
    unfold dSlot
    rw [dRatio.fderiv_eq]
  rw [hE,dSlot_mul i hσ hD]
  ring

theorem actual_angle_dotG_same_form (U H : ℂ) (θ : ℝ)
    (hχ : chiAngle U θ≠0) :
    HasDerivAt (gAngle U H) (secondZ U (cosAngle θ) (sinAngle θ) H/chiAngle U θ) θ := by
  rw [exact_auxiliary_secondZ U (cosAngle θ) (sinAngle θ) H hχ]
  have h : ((-sinAngle θ*H/(2*chiAngle U θ))/chiAngle U θ)=
      -sinAngle θ*H/(2*(chiAngle U θ)^2) := by
    rw [div_div,pow_two]
    ring
  change HasDerivAt (gAngle U H) ((-sinAngle θ*H/(2*chiAngle U θ))/chiAngle U θ) θ
  rw [h]
  exact actual_gAngle_derivative U H θ hχ

theorem actual_second_field_phase_identity (χ χbar Q : ℂ) (D : ℝ)
    (χ0 : χ≠0) (hD : (D:ℂ)=χbar*χ) :
    2*D*(Q/χ).re=2*(χbar*Q).re := by
  have h : ((D:ℂ)*(Q/χ))=χbar*Q := by
    rw [hD]
    field_simp
  have H := congrArg Complex.re h
  simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,←mul_assoc] using
    congrArg (fun q : ℝ=>2*q) H

#print axioms actual_angular_theta_source
#print axioms actual_angular_theta_normalized_contraction
#print axioms actual_angle_dotG_same_form
#print axioms actual_second_field_phase_identity
end
end EMClassification.Tod3.StationaryTransform

