import integration_tod3.RecoveryActualGreenSphereSteps

/-! From a genuine unit-mass radial step to the actual spherical
face reading. The sharp uniform error is independent of shell
thickness and retains the fixed physical angular measure. -/
namespace EMClassification.Tod3.Recovery
open Set Filter MeasureTheory Metric Function Tod4
open scoped Topology ContDiff
noncomputable section

def actualMPRadialAverage (u v : ℝ) (f : ℝ→ℝ) : ℝ :=
  ∫ t in Ioi (0:ℝ),deriv (actualMPRadialRise u v) t*f t

theorem actual_MP_radial_average_integrable
    (u v : ℝ) (_u0 : 0<u) (uv : u<v) (f : ℝ→ℝ) (fc : ContinuousOn f (Icc u v)) :
    Integrable (fun t=>deriv (actualMPRadialRise u v) t*f t) volume := by
  let d := deriv (actualMPRadialRise u v)
  let p := fun t : ℝ=>d t * f t
  have k1 : ContDiff ℝ 1 (actualMPRadialRise u v) := (actual_MP_rise_smooth u v).of_le (by simp)
  have dc : Continuous d := ((k1.fderiv_right (m:=0) (by simp)).clm_apply
    (contDiff_const (c:=(1:ℝ)))).continuous
  have H : IntegrableOn p (Icc u v) := (dc.continuousOn.mul fc).integrableOn_compact isCompact_Icc
  have e : (Icc u v).indicator p=p := by
    funext t
    by_cases ht : t∈Icc u v
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht]
      change 0=d t*f t
      rw [show d t=0 from actual_MP_rise_deriv_off_shell u v t uv ht,zero_mul]
  change Integrable p volume
  rw [←e]
  exact (integrable_indicator_iff measurableSet_Icc).mpr H

theorem actual_MP_radial_average_price
    (u v : ℝ) (u0 : 0<u) (uv : u<v) (f : ℝ→ℝ) (c ε : ℝ)
    (fc : ContinuousOn f (Icc u v))
    (close : ∀ t∈Icc u v,|f t-c|≤ε) :
    |actualMPRadialAverage u v f-c|≤ε := by
  let d := deriv (actualMPRadialRise u v)
  have H := actual_MP_rise_deriv_mass u v u0 uv
  have fi := (actual_MP_radial_average_integrable u v u0 uv f fc).integrableOn (s:=Ioi (0:ℝ))
  have ci := (H.1.const_mul c).integrableOn (s:=Ioi (0:ℝ))
  have dif : IntegrableOn (fun t=>d t*(f t-c)) (Ioi (0:ℝ)) := by
    have E : (fun t=>d t*(f t-c))=(fun t=>d t*f t-c*d t) := funext (fun t=>by ring)
    rw [E]
    exact fi.sub ci
  have EE : (∫ t in Ioi (0:ℝ),d t*(f t-c))=actualMPRadialAverage u v f-c := by
    have E : (fun t=>d t*(f t-c))=(fun t=>d t*f t-c*d t) := funext (fun t=>by ring)
    rw [E,integral_sub fi ci,integral_const_mul,H.2.2,mul_one]
    rfl
  rw [←EE]
  calc
    _≤∫ t in Ioi (0:ℝ),|d t*(f t-c)| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ:=volume.restrict (Ioi (0:ℝ))) (fun t=>d t*(f t-c))
    _≤∫ t in Ioi (0:ℝ),ε*d t := by
      apply setIntegral_mono_on dif.abs (H.1.const_mul ε).integrableOn measurableSet_Ioi
      intro t _
      by_cases h : t∈Icc u v
      · rw [abs_mul,abs_of_nonneg (H.2.1 t)]
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left (close t h) (H.2.1 t)
      · change |d t*(f t-c)|≤ε*d t
        rw [show d t=0 from actual_MP_rise_deriv_off_shell u v t uv h,zero_mul,mul_zero,abs_zero]
    _=_ := by rw [integral_const_mul,H.2.2,mul_one]

theorem actual_MP_normal_sphere_average_error
    (u v : ℝ) (u0 : 0<u) (uv : u<v) (Q : ℝ→GraphUnitSphere→ℝ)
    (F : GraphUnitSphere→ℝ) (ε : ℝ)
    (radialC : ∀ a,ContinuousOn (fun r=>Q r a) (Icc u v))
    (areaF : Integrable F (volume : Measure SpaceModel).toSphere)
    (areaQ : Integrable (fun a=>actualMPRadialAverage u v (fun r=>Q r a))
      (volume : Measure SpaceModel).toSphere)
    (close : ∀ r∈Icc u v,∀ a,|Q r a-F a|≤ε) :
    |(∫ a : GraphUnitSphere,actualMPRadialAverage u v (fun r=>Q r a)
      ∂(volume : Measure SpaceModel).toSphere)-
       ∫ a : GraphUnitSphere,F a ∂(volume : Measure SpaceModel).toSphere|≤4*Real.pi*ε := by
  let μ := (volume : Measure SpaceModel).toSphere
  let E := fun a=>actualMPRadialAverage u v (fun r=>Q r a)-F a
  have p (a : GraphUnitSphere) : |E a|≤ε :=
    actual_MP_radial_average_price u v u0 uv (fun r=>Q r a) (F a) ε (radialC a)
      (fun r h=>close r h a)
  have EI : Integrable E μ := areaQ.sub areaF
  rw [←integral_sub areaQ areaF]
  calc
    |∫ a,E a ∂μ|≤∫ a,|E a| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=μ) E
    _≤∫ _ : GraphUnitSphere,ε ∂μ := integral_mono_ae EI.abs (integrable_const _) (Eventually.of_forall p)
    _=_ := by rw [integral_const,actualNewton_sphere_area,smul_eq_mul]

#print axioms actual_MP_radial_average_integrable
#print axioms actual_MP_radial_average_price
#print axioms actual_MP_normal_sphere_average_error
end
end EMClassification.Tod3.Recovery
