import integration_tod3.RestActualHarmonicTwistRadial
import Mathlib.Analysis.Complex.Basic

namespace EMClassification.Tod3.RestHarmonic
open Set Filter RestNewton
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem rest_actual_radius_times_twist_log_primitive_zero :
    Tendsto (fun r=>r*restActualTwistRadialPrimitive r) atTop (𝓝 0) := by
  have Z : Tendsto (fun r : ℝ=>r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have D : Tendsto (fun r : ℝ=>Real.log r/r) atTop (𝓝 0) := by
    have H := actual_rest_log_half_over_radius_zero.add (Z.const_mul (Real.log 2))
    simp only [mul_zero,add_zero] at H
    apply H.congr'
    filter_upwards [eventually_ge_atTop (2:ℝ)] with r hr
    have r0 : 0<r := by linarith only [hr]
    have E : Real.log r=Real.log (r/2)+Real.log 2 := by
      rw [←Real.log_mul (half_pos r0).ne' (by norm_num : (2:ℝ)≠0)]
      congr 1
      ring
    rw [E,add_div,div_eq_mul_inv (Real.log 2)]
  have H := ((D.const_mul (2:ℝ)).add (Z.const_mul (3:ℝ))).div_const 4
  simp only [mul_zero,add_zero,zero_div] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (2:ℝ)] with r hr
  have r0 : 0<r := by linarith only [hr]
  unfold restActualTwistRadialPrimitive
  field_simp [r0.ne']

theorem rest_actual_radius_times_normalized_twist_zero
    (ψ : ℝ→ℝ) (C : ℝ)
    (h : ∀ᶠ r in atTop,|ψ r|≤C*restActualTwistRadialPrimitive r) :
    Tendsto (fun r=>r*ψ r) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have T := rest_actual_radius_times_twist_log_primitive_zero.const_mul C
  simp only [mul_zero] at T
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ?_ T
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with r hr r0
  rw [sub_zero,Real.norm_eq_abs,abs_mul,abs_of_nonneg r0]
  exact (mul_le_mul_of_nonneg_left hr r0).trans_eq (by ring)

theorem rest_actual_true_Ernst_monopole_from_same_component_limits
    (f u v ψ : ℝ→ℝ) (B a b : ℝ)
    (hf : Tendsto (fun r=>r*(f r-1)) atTop (𝓝 (-B)))
    (hu : Tendsto (fun r=>r*u r) atTop (𝓝 a))
    (hv : Tendsto (fun r=>r*v r) atTop (𝓝 b))
    (hψ : Tendsto (fun r=>r*ψ r) atTop (𝓝 0)) :
    let Φ := fun r : ℝ=>(u r:ℂ)+Complex.I*(v r:ℂ)
    let E := fun r : ℝ=>((f r-(u r)^2-(v r)^2:ℝ):ℂ)+Complex.I*(ψ r:ℂ)
    Tendsto (fun r : ℝ=>(r:ℂ)*(E r-1)) atTop (𝓝 (-(B:ℂ))) ∧
    Tendsto (fun r : ℝ=>(r:ℂ)*Φ r) atTop (𝓝 ((a:ℂ)+Complex.I*(b:ℂ))) := by
  have invR : Tendsto (fun r : ℝ=>r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have n (w : ℝ→ℝ) (c : ℝ) (H : Tendsto (fun r=>r*w r) atTop (𝓝 c)) :
      Tendsto (fun r=>r*(w r)^2) atTop (𝓝 0) := by
    have H' := (H.pow 2).mul invR
    rw [mul_zero] at H'
    apply H'.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    have r0 : 0<r := zero_lt_one.trans_le hr
    field_simp [r0.ne']
  have e := (hf.sub (n u a hu)).sub (n v b hv)
  simp only [sub_zero] at e
  have lift (w : ℝ→ℝ) (c : ℝ) (H : Tendsto w atTop (𝓝 c)) :
      Tendsto (fun r=>(w r:ℂ)) atTop (𝓝 (c:ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp H
  have E' := (lift _ _ e).add ((lift _ _ hψ).const_mul Complex.I)
  have Q' := (lift _ _ hu).add ((lift _ _ hv).const_mul Complex.I)
  constructor
  · simp only [Complex.ofReal_neg,Complex.ofReal_zero,mul_zero,add_zero] at E'
    apply E'.congr
    intro r
    push_cast
    ring
  · apply Q'.congr
    intro r
    push_cast
    ring

#print axioms rest_actual_radius_times_twist_log_primitive_zero
#print axioms rest_actual_radius_times_normalized_twist_zero
#print axioms rest_actual_true_Ernst_monopole_from_same_component_limits
end
end EMClassification.Tod3.RestHarmonic