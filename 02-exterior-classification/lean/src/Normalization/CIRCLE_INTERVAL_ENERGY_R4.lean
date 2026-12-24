import TOD2_NORM_CIRCLE_OSCILLATION_R2
import TOD2_NORM_ACTUAL_POLAR_TWIST_FLUX_R4

/-! The angular interval is the actual branch (-π,π)
of polar coordinates. The basepoint is the field value at
the start of that same curve, not an extra parameter. -/
namespace EMClassification
open Set MeasureTheory
open scoped Real ContDiff
noncomputable section
set_option maxRecDepth 4100
set_option maxHeartbeats 1700000

theorem norm_actual_twist_oscillation_on_interval (Φ dΦ : ℝ→ℂ)
    (a b : ℝ) (hab : a<b)
    (cΦ : ContinuousOn Φ (Icc a b)) (cd : ContinuousOn dΦ (Icc a b))
    (hΦ : ∀t∈Ioo a b,HasDerivAt Φ (dΦ t) t) :
    |∫t in a..b,2*(star (Φ t-Φ a)*dΦ t).im|≤
      (2*(b-a))*(∫t in a..b,‖dΦ t‖^2) := by
  let f := fun t=>Φ (t+a)
  let g := fun t=>dΦ (t+a)
  have ca : Continuous (fun t:ℝ=>t+a) := continuous_id.add continuous_const
  have closed : MapsTo (fun t:ℝ=>t+a) (Icc 0 (b-a)) (Icc a b) := by
    intro t ht
    exact ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have open' : MapsTo (fun t:ℝ=>t+a) (Ioo 0 (b-a)) (Ioo a b) := by
    intro t ht
    exact ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have df (t : ℝ) (ht : t∈Ioo 0 (b-a)) : HasDerivAt f (g t) t := by
    have da : HasDerivAt (fun x:ℝ=>x+a) 1 t := (hasDerivAt_id t).add_const a
    have G := (hΦ (t+a) (open' ht)).hasFDerivAt.comp_hasDerivAt t da
    simpa only [f,g,Function.comp_def,ContinuousLinearMap.toSpanSingleton_apply,one_smul] using G
  have major := original_twist_circle_oscillation f g (b-a) (sub_pos.mpr hab)
    (cΦ.comp ca.continuousOn closed) (cd.comp ca.continuousOn closed) df
  have L : (∫t in (0:ℝ)..(b-a),2*(star (f t-f 0)*g t).im)=
      ∫t in a..b,2*(star (Φ t-Φ a)*dΦ t).im := by
    have B := intervalIntegral.integral_comp_add_right (a:=(0:ℝ)) (b:=b-a)
      (fun t=>2*(star (Φ t-Φ a)*dΦ t).im) a
    simpa only [f,g,zero_add,sub_add_cancel] using B
  have U : (∫t in (0:ℝ)..(b-a),‖g t‖^2)=∫t in a..b,‖dΦ t‖^2 := by
    have B := intervalIntegral.integral_comp_add_right (a:=(0:ℝ)) (b:=b-a)
      (fun t=>‖dΦ t‖^2) a
    simpa only [g,zero_add,sub_add_cancel] using B
  rwa [L,U] at major

theorem norm_actual_physical_circle_speed_le_radius (r θ : ℝ) (hr : 0≤r) :
    ‖normPhysicalCircleVelocity r θ‖≤r := by
  rw [Prod.norm_def]
  apply max_le
  · change ‖-r*Real.sin θ‖≤r
    rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) hr).trans_eq (mul_one r)
  · change ‖r*Real.cos θ‖≤r
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) hr).trans_eq (mul_one r)

theorem norm_actual_angular_field_derivative (Φ : NormPlane→ℂ) (r θ : ℝ)
    (hΦ : DifferentiableAt ℝ Φ (normPhysicalCircle r θ)) (hr : 0≤r) :
    let x := normPhysicalCircle r θ
    let v := normPhysicalCircleVelocity r θ
    HasDerivAt (fun t=>Φ (normPhysicalCircle r t)) ((fderiv ℝ Φ x) v) θ ∧
      ‖(fderiv ℝ Φ x) v‖^2≤r^2*‖fderiv ℝ Φ x‖^2 := by
  intro x v
  refine ⟨hΦ.hasFDerivAt.comp_hasDerivAt θ (norm_actual_circle_parametric_velocity r θ),?_⟩
  have D : ‖(fderiv ℝ Φ x) v‖≤‖fderiv ℝ Φ x‖*r :=
    ((fderiv ℝ Φ x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_left (norm_actual_physical_circle_speed_le_radius r θ hr) (norm_nonneg _))
  calc
    _ ≤ (‖fderiv ℝ Φ x‖*r)^2 := pow_le_pow_left₀ (norm_nonneg _) D _
    _ = _ := by ring

theorem norm_actual_complex_circle_wedge_read (z z₀ dz : ℂ) :
    2*(star (z-z₀)*dz).im =
      2*((z.re-z₀.re)*dz.im-(z.im-z₀.im)*dz.re) := by
  rw [Complex.mul_im]
  simp only [Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im]
  ring

end
end EMClassification
#print axioms EMClassification.norm_actual_twist_oscillation_on_interval
#print axioms EMClassification.norm_actual_angular_field_derivative
#print axioms EMClassification.norm_actual_complex_circle_wedge_read

