import _native_ldh_flux_15.C30RSeatFluxFaceMovingGram
import _native_ldh_flux_15.C30RSeatFluxFaceErnstData
import integration_tod3.RestActualSpatialTwoformCofactor

/-! The actual finite-face paired electric reading, including both corrected
Komar components, the projective curvature subtraction and the true Gram
density. No convergence of an electric vector or independent norm bound. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 SpinClifford SpinEnd RestHarmonic Recovery ChartCovariance StationaryRicci
open scoped Topology ContDiff BigOperators Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel

def trueFinitePairedElectricFormValue (u φ:ℂ)(q:ℝ)(F:Ix4→ChartBilinear)(a b:E):ℝ:=
  let m:=(-star u)/(2*u)
  let c:=actualSpinOriginalFiniteFaceCurvatureFourRealCoefficients u φ q
  let β:=(1-1/u).im
  m.im*F 2 a b+m.re*F 3 a b-(β/2)*(∑i:Ix4,c i*F i a b)

theorem true_native_electric_pair_at_a_point_uses_the_same_two_original_complex_forms_and_the_same_curvature
    (u φ:ℂ)(q:ℝ)(F:Ix4→Cov2)(y a b:E):
    trueFinitePairedElectricFormValue u φ q (fun i=>chartB (F i) y) a b=
      (((-star u)/(2*u))*actualSpinOriginalFiniteFaceComplexTwo (F 2) (F 3) y a b).im-
        ((1-1/u).im/2)*actualSpinOriginalFiniteFaceProjectiveCurvatureRead F y a b u φ q:=by
  rw [actual_spin_the_true_original_face_projective_curvature_value_is_exactly_the_four_native_physical_form_combination]
  simp only [trueFinitePairedElectricFormValue,actualSpinOriginalFiniteFaceComplexTwo,Complex.mul_im]
  ring

theorem actual_finite_face_metric_Gram_determinant_is_strictly_positive
    (R:ChartBilinear)(J:V→L[ℝ]E)(sy:∀u v,R u v=R v u)(pd:∀v:V,v≠0→0<R (J v) (J v)):
    0<(actualNativeFiniteFaceGram R (fun i=>J (endUnitAxis i))).det:=by
  let h:=actualNativeFiniteFaceGram R (fun i=>J (endUnitAxis i))
  have pos(u:Tangent)(ne:u≠0):0<spinPhysicalQuadratic h u:=by
    let v:V:=WithLp.toLp 2 u
    have vn:v≠0:=fun w=>ne (congrArg (fun a:V=>a.ofLp) w)
    exact (pd v vn).trans_eq (actual_native_the_true_finite_face_written_Gram_reads_the_same_actual_quadratic_on_every_section_tangent R J v)
  obtain ⟨gram,ori⟩:=actual_spin_coframe_gram_positive h (fun i j=>sy _ _) pos
  change 0<h.det
  rw [←gram,Matrix.det_mul,Matrix.det_transpose]
  exact mul_pos ori ori

def trueFinitePairedElectricConormal (r:ChartBilinear)(j:V→L[ℝ]E)(L:E→L[ℝ]E)(u φ:ℂ)(q:ℝ)
    (F:Ix4→ChartBilinear)(ℓ:V→L[ℝ]ℝ):ℝ:=
  let h:=actualNativeFiniteFaceGram r (fun i=>j (endUnitAxis i))
  let a:=fun i=>L (j (endUnitAxis i))
  ∑i:Ix3,ℓ (endUnitAxis i)*trueFinitePairedElectricFormValue u φ q F (a (actualSpatialNext i)) (a (actualSpatialPrev i))/Real.sqrt h.det

theorem moving_original_Ernst_forms_and_incident_spacelike_jet_pay_the_entire_actual_finite_face_electric_conormal
    {I:Type*}{f:Filter I}{r:I→ChartBilinear}{r₀:ChartBilinear}{j:I→V→L[ℝ]E}{j₀:V→L[ℝ]E}
    {L:I→E→L[ℝ]E}{L₀:E→L[ℝ]E}{u φ:I→ℂ}{u₀ φ₀:ℂ}{q:I→ℝ}{q₀:ℝ}
    {F:I→Ix4→ChartBilinear}{F₀:Ix4→ChartBilinear}{ℓ:I→V→L[ℝ]ℝ}{ℓ₀:V→L[ℝ]ℝ}
    (rl:Tendsto r f (𝓝 r₀))(jl:Tendsto j f (𝓝 j₀))(proj:Tendsto L f (𝓝 L₀))
    (ul:Tendsto u f (𝓝 u₀))(pl:Tendsto φ f (𝓝 φ₀))(ql:Tendsto q f (𝓝 q₀))
    (fl:∀i,Tendsto (fun x=>F x i) f (𝓝 (F₀ i)))(normal:Tendsto ℓ f (𝓝 ℓ₀))(un:u₀≠0)(qn:q₀≠0)
    (sy:∀a b,r₀ a b=r₀ b a)(pd:∀a:V,a≠0→0<r₀ (j₀ a) (j₀ a)):
    Tendsto (fun x=>trueFinitePairedElectricConormal (r x) (j x) (L x) (u x) (φ x) (q x) (F x) (ℓ x)) f
      (𝓝 (trueFinitePairedElectricConormal r₀ j₀ L₀ u₀ φ₀ q₀ F₀ ℓ₀)):=by
  let h₀:=actualNativeFiniteFaceGram r₀ (fun i=>j₀ (endUnitAxis i))
  let h:=fun x=>actualNativeFiniteFaceGram (r x) (fun i=>j x (endUnitAxis i))
  have hl:Tendsto h f (𝓝 h₀):=actual_finite_face_Gram_is_continuous_in_the_tangent_map_and_the_spacetime_metric rl jl
  have det:Continuous (fun h:SpinRealMatrix=>h.det):=continuous_id.matrix_det
  have dh:=Real.continuous_sqrt.continuousAt.tendsto.comp (det.continuousAt.tendsto.comp hl)
  have nz:(Real.sqrt h₀.det)≠0:=(Real.sqrt_pos.mpr (actual_finite_face_metric_Gram_determinant_is_strictly_positive r₀ j₀ sy pd)).ne'
  let a:=fun x i=>L x (j x (endUnitAxis i))
  let a₀:=fun i=>L₀ (j₀ (endUnitAxis i))
  have al(i:Ix3):Tendsto (fun x=>a x i) f (𝓝 (a₀ i)):=moving_apply proj (moving_apply jl tendsto_const_nhds)
  have v(k l:Ix3)(m:Ix4):Tendsto (fun x=>F x m (a x k) (a x l)) f (𝓝 (F₀ m (a₀ k) (a₀ l))):=
    moving_apply (moving_apply (fl m) (al k)) (al l)
  have coef:=each_true_finite_face_projective_curvature_coefficient_converges_from_the_three_original_potential_values ul pl ql un qn
  have mu:=(ul.star.neg).div (ul.const_mul (2:ℂ)) (mul_ne_zero (by norm_num) un)
  have β:=Complex.continuous_im.continuousAt.tendsto.comp ((tendsto_const_nhds (x:=(1:ℂ))).sub ((tendsto_const_nhds (x:=(1:ℂ))).div ul un))
  have val(k l:Ix3):Tendsto (fun x=>trueFinitePairedElectricFormValue (u x) (φ x) (q x) (F x) (a x k) (a x l)) f
      (𝓝 (trueFinitePairedElectricFormValue u₀ φ₀ q₀ F₀ (a₀ k) (a₀ l))):=by
    have p:=(Complex.continuous_im.continuousAt.tendsto.comp mu).mul (v k l 2)
    have b:=(Complex.continuous_re.continuousAt.tendsto.comp mu).mul (v k l 3)
    exact (p.add b).sub ((β.div_const 2).mul (tendsto_finsetSum Finset.univ (fun m _=>(coef m).mul (v k l m))))
  apply tendsto_finsetSum Finset.univ
  intro i _
  exact ((moving_apply normal (tendsto_const_nhds (x:=endUnitAxis i))).mul (val (actualSpatialNext i) (actualSpatialPrev i))).div dh nz

theorem genuine_electric_conormal_with_any_orientation_is_bounded_of_its_unoriented_physical_limit
    {I:Type*}{f:Filter I}{e w:I→ℝ}{a:ℝ}(l:Tendsto w f (𝓝 a))(read:∀ᶠi in f,e i=w i ∨ e i= -w i):
    ∃B:ℝ,∀ᶠi in f,|e i|≤B:=by
  refine ⟨|a|+1,?_⟩
  filter_upwards [read,l.abs.eventually_le_const (lt_add_one _)] with i h b
  rcases h with h|h <;> simpa only [h,abs_neg] using b

#print axioms true_native_electric_pair_at_a_point_uses_the_same_two_original_complex_forms_and_the_same_curvature
#print axioms moving_original_Ernst_forms_and_incident_spacelike_jet_pay_the_entire_actual_finite_face_electric_conormal
end
end EMClassification.Tod3.C30RSeatFlux
