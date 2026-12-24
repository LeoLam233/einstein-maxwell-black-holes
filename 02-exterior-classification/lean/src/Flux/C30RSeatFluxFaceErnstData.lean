import _native_ldh_flux_15.C30RSeatFluxCompatFourForms
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 SpinClifford SpinEnd
open scoped Topology ContDiff BigOperators Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

theorem each_true_finite_face_projective_curvature_coefficient_converges_from_the_three_original_potential_values
    {I:Type*}{f:Filter I}{u φ:I→ℂ}{q:I→ℝ}{u₀ φ₀:ℂ}{q₀:ℝ}
    (ul:Tendsto u f (𝓝 u₀))(pl:Tendsto φ f (𝓝 φ₀))(ql:Tendsto q f (𝓝 q₀))(up:u₀≠0)(qp:q₀≠0):
    ∀i:Ix4,Tendsto (fun x=>actualSpinOriginalFiniteFaceCurvatureFourRealCoefficients (u x) (φ x) (q x) i)
      f (𝓝 (actualSpinOriginalFiniteFaceCurvatureFourRealCoefficients u₀ φ₀ q₀ i)):=by
  let b:=fun x:I=>-(2*Complex.normSq (u x)/q x)
  let b₀:= -(2*Complex.normSq u₀/q₀)
  have re:Tendsto b f (𝓝 b₀):=(((Complex.continuous_normSq.continuousAt.tendsto.comp ul).const_mul 2).div ql qp).neg
  have cx:Tendsto (fun x=>(b x:ℂ)) f (𝓝 (b₀:ℂ)):=Complex.continuous_ofReal.continuousAt.tendsto.comp re
  have v:=(pl.div ul up).star
  have e:=(cx.mul v).mul ul.star
  have mu:=(ul.star.neg).div (ul.const_mul (2:ℂ)) (mul_ne_zero (by norm_num) up)
  have h:=((cx.mul ((tendsto_const_nhds (x:=(1:ℂ))).sub (v.mul pl))).mul mu)
  intro i
  fin_cases i
  · exact Complex.continuous_re.continuousAt.tendsto.comp e
  · exact (Complex.continuous_im.continuousAt.tendsto.comp e).neg
  · exact Complex.continuous_re.continuousAt.tendsto.comp h
  · exact (Complex.continuous_im.continuousAt.tendsto.comp h).neg

#print axioms each_true_finite_face_projective_curvature_coefficient_converges_from_the_three_original_potential_values
end
end EMClassification.Tod3.C30RSeatFlux
