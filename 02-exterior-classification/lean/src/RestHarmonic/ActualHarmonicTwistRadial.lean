import integration_tod3.RestNewtonActualHarmonicFarRays
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The actual normalized twist primitive keeps the endpoint
logarithm when integrating its same radial differential.
No stronger r⁻² rate is silently used. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter RestNewton
open scoped Topology
noncomputable section
set_option autoImplicit false

def restActualTwistRadialPrimitive (r : ℝ) : ℝ :=
  (2*Real.log r+3)/(4*r^2)

theorem rest_actual_twist_radial_primitive_derivative (r : ℝ) (r0 : 0<r) :
    HasDerivAt restActualTwistRadialPrimitive (-(1+Real.log r)/r^3) r := by
  have X := ((Real.hasDerivAt_log r0.ne').const_mul 2).add_const 3
  have Y := ((hasDerivAt_id r).pow 2).const_mul (4:ℝ)
  have D := X.div Y (show 4*r^2≠0 by positivity)
  change HasDerivAt restActualTwistRadialPrimitive
    ((2*r⁻¹*(4*r^2)-(2*Real.log r+3)*(4*(2*r^1*1)))/(4*r^2)^2) r at D
  have E : (2*r⁻¹*(4*r^2)-(2*Real.log r+3)*(4*(2*r^1*1)))/(4*r^2)^2=
      -(1+Real.log r)/r^3 := by
    field_simp [r0.ne']
    ring
  rwa [E] at D

theorem rest_actual_twist_radial_primitive_zero :
    Tendsto restActualTwistRadialPrimitive atTop (𝓝 0) := by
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
  have H := (((D.const_mul (2:ℝ)).add (Z.const_mul (3:ℝ))).mul Z).div_const 4
  simp only [mul_zero,add_zero,zero_div] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (2:ℝ)] with r hr
  have r0 : 0<r := by linarith only [hr]
  unfold restActualTwistRadialPrimitive
  field_simp [r0.ne']

theorem rest_actual_normalized_twist_radial_log_rate
    (f d : ℝ→ℝ) (R C : ℝ) (R1 : 1≤R) (_C0 : 0≤C)
    (dF : ∀ r≥R,HasDerivAt f (d r) r)
    (lim : Tendsto f atTop (𝓝 0))
    (bound : ∀ r≥R,|d r|≤C*((1+Real.log r)/r^3))
    (r : ℝ) (hr : R≤r) :
    |f r|≤C*restActualTwistRadialPrimitive r := by
  let p := restActualTwistRadialPrimitive
  have N (q : ℝ) (q1 : |q|≤1) : 0≤q*f r+C*p r := by
    let A (t : ℝ) := q*f t+C*p t
    have D (t : ℝ) (h : R≤t) : HasDerivAt A
        (q*d t+C*(-(1+Real.log t)/t^3)) t :=
      ((dF t h).const_mul q).add
        ((rest_actual_twist_radial_primitive_derivative t (zero_lt_one.trans_le (R1.trans h))).const_mul C)
    have dec : AntitoneOn A (Ici R) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici _) (fun t ht=>(D t ht).continuousAt.continuousWithinAt)
        (fun t ht=>(D t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have Rr : R≤t := interior_subset ht
      rw [(D t Rr).deriv]
      have J : q*d t≤C*((1+Real.log t)/t^3) := calc
        _≤|q*d t| := le_abs_self _
        _=|q| * |d t| := abs_mul _ _
        _≤1*|d t| := mul_le_mul_of_nonneg_right q1 (abs_nonneg _)
        _≤_ := by rw [one_mul]; exact bound t Rr
      rw [neg_div]
      linarith only [J]
    have L : Tendsto A atTop (𝓝 0) := by
      unfold A p
      simpa only [mul_zero,add_zero] using
        (lim.const_mul q).add (rest_actual_twist_radial_primitive_zero.const_mul C)
    exact le_of_tendsto L ((eventually_ge_atTop r).mono
      (fun t h=>dec hr (hr.trans h) h))
  refine abs_le.mpr ⟨?_,?_⟩
  · have H := N 1 (by norm_num)
    linarith only [H]
  · have H := N (-1) (by norm_num)
    linarith only [H]

#print axioms rest_actual_twist_radial_primitive_derivative
#print axioms rest_actual_twist_radial_primitive_zero
#print axioms rest_actual_normalized_twist_radial_log_rate
end
end EMClassification.Tod3.RestHarmonic