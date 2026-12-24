import TOD4_HORIZONTAL_PRODUCT_BRACKET_R2

/-! The actual C30R shifted Killing primitive reduces in the same
stationary chart to m(dτ/a−α). These are genuine covectors with
the original t₀, chosen local w, and prescribed spatial w_sp. -/
namespace EMClassification.Tod4
open Set Filter Function
noncomputable section

theorem horizontalCurvature_primitive_scale
    (a D q ell s m : ℝ)
    (ha : a ≠ 0) (hD : D ≠ 0) (hE : ell ≠ 0) (hs : 1+s ≠ 0)
    (hA : a^2=1-s^2) (hEll : ell=(1-s)/(1+s))
    (hM : m=(1+s)^2*q/(2*D)) :
    a*q/(2*ell*D)=m/a := by
  have he : ell*(1+s)=1-s := (eq_div_iff hs).1 hEll
  have hA' : a^2=ell*(1+s)^2 := by
    rw [hA,show (1+s)^2 = (1+s)*(1+s) by ring,←mul_assoc,he]
    ring
  rw [hM,div_div]
  have h₁ : 2*ell*D ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hE) hD
  have h₂ : 2*D*a ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hD) ha
  apply (div_eq_div_iff h₁ h₂).2
  calc
    _ = 2*D*q*a^2 := by ring
    _ = _ := by rw [hA']; ring

theorem horizontalCurvature_physical_primitive_slots
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a D q ell f m : ℝ)
    (dτ ξ w wι wsp t₀ Yflat : E →L[ℝ] ℝ)
    (hD : D ≠ 0) (hQ : q ≠ 0) (hE : ell ≠ 0) (ha : a ≠ 0)
    (hq : q = 1-ell*f) (ht₀ : t₀=(-f) • dτ+ξ)
    (hw : w=(1-D) • dτ+wι) (hSp : wsp=(-ell*(D/q)) • ξ)
    (hY : Yflat=a • (t₀-(f/D) • w)) (hA : a*q/(2*ell*D)=m/a) :
    let α := a⁻¹ • (wsp-wι)
    (1/2:ℝ) • Yflat + (a/(2*ell)) • (D⁻¹ • w+dτ) =
      m • (a⁻¹ • dτ-α) := by
  let α := a⁻¹ • (wsp-wι)
  have hEq : (1/2:ℝ) • Yflat + (a/(2*ell)) • (D⁻¹ • w+dτ) =
      (a*q/(2*ell*D)) • (dτ+wι-wsp) := by
    rw [hY,ht₀,hw,hSp]
    apply ContinuousLinearMap.ext
    intro u
    simp only [add_apply,sub_apply,smul_apply,smul_eq_mul]
    field_simp
    rw [hq]
    ring
  dsimp only
  rw [hEq,hA]
  apply ContinuousLinearMap.ext
  intro u
  simp only [add_apply,sub_apply,smul_apply,smul_eq_mul]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.horizontalCurvature_primitive_scale
#print axioms EMClassification.Tod4.horizontalCurvature_physical_primitive_slots