import C30RTod5TheTrueAdjointAngularDriftCanUseSmoothAbsoluteRegularizationWithAUniformPhysicalWeakErrorR6
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace EMClassification.Tod4
open Set Function Filter Topology MeasureTheory
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- A divergence on a closed measured surface has zero integral.
Consequently a uniform one-sided error controls its entire L¹ norm,
with no sign assumption on the eventual smooth test. -/
theorem c30rTod5_a_true_zero_mean_angular_divergence_with_lower_error_has_a_two_sided_weighted_weak_price
    {Y:Type*}[MeasurableSpace Y](μ:Measure Y)[IsFiniteMeasure μ]
    (F q:Y→ℝ)(δ B:ℝ)(δp:0≤δ)(Bp:0≤B)
    (Fi:Integrable F μ)(qF:Integrable (fun x=>q x*F x) μ)
    (lower:∀ᵐ x ∂μ,-δ≤F x)(bounded:∀ᵐ x ∂μ,|q x|≤B)
    (conserve:∫x,F x ∂μ=0):
    |∫ x,q x*F x ∂μ|≤B*(μ.real univ*(2*δ)) := by
  have inAbs:Integrable (fun x=>|F x|) μ:=Fi.abs
  have both:∀ᵐx ∂μ,|F x|≤F x+2*δ:=lower.mono (fun x h=>by
    by_cases p:0≤F x
    · rw [abs_of_nonneg p]
      linarith only [δp]
    · rw [abs_of_neg (lt_of_not_ge p)]
      linarith only [h])
  have absF:(∫ x,|F x| ∂μ)≤μ.real univ*(2*δ):=by
    calc
      _≤∫x,(F x+2*δ) ∂μ:=integral_mono_ae inAbs (Fi.add (integrable_const _)) both
      _=_:=by rw [integral_add Fi (integrable_const _),conserve,zero_add,integral_const,smul_eq_mul]
  have pb:∀ᵐx ∂μ,|q x*F x|≤B*|F x|:=bounded.mono (fun x h=>by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _))
  calc
    _≤∫x,|q x*F x| ∂μ:=by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ:=μ) (f:=fun x=>q x*F x))
    _≤∫x,B*|F x| ∂μ:=integral_mono_ae qF.abs (inAbs.const_mul B) pb
    _=B*(∫x,|F x| ∂μ):=integral_const_mul _ _
    _≤_:=mul_le_mul_of_nonneg_left absF Bp

/-- The exact conservation estimate supplies both lower test bounds
for the regularized density and its negative test. Thus the resulting
absolute value, not merely a one-sided subsolution, is weakly harmonic. -/
theorem c30rTod5_the_two_sided_conservation_price_pays_exact_weak_solubility_of_the_true_angular_absolute_value
    {Y:Type*}[MeasurableSpace Y](μ:Measure Y)
    (u q:Y→ℝ)(K:ℝ)(Kp:0≤K)(qi:Integrable q μ)
    (ui:Integrable (fun y=>abs (u y)*q y) μ)
    (fi:∀ε∈Ioo (0:ℝ) 1,Integrable (fun y=>c30rTod5AngularAbsRegularization ε (u y)*q y) μ)
    (price:∀ε∈Ioo (0:ℝ) 1,|∫ y,c30rTod5AngularAbsRegularization ε (u y)*q y ∂μ|≤ε*K):
    ∫ y,abs (u y)*q y ∂μ=0:=by
  have lo:=c30rTod5_an_original_angular_weak_test_with_convex_regularization_error_passes_to_the_true_absolute_density
    μ u q K Kp qi ui fi (fun ε E=>by simpa only [neg_mul] using (abs_le.mp (price ε E)).1)
  have neg (r:Y→ℝ):(∫ y,r y*(-q y) ∂μ)= -(∫y,r y*q y ∂μ):=by
    simp only [mul_neg,integral_neg]
  have ni(r:Y→ℝ)(hi:Integrable (fun y=>r y*q y) μ):Integrable (fun y=>r y*(-q y)) μ:=by
    have eq:(fun y=>r y*(-q y))=-(fun y=>r y*q y):=by
      funext y
      change r y*(-q y)=-(r y*q y)
      exact mul_neg _ _
    rw [eq]
    exact hi.neg
  have hi:=c30rTod5_an_original_angular_weak_test_with_convex_regularization_error_passes_to_the_true_absolute_density
    μ u (fun y=> -q y) K Kp qi.neg
    (ni (fun y=>abs (u y)) ui) (fun ε E=>ni (fun y=>c30rTod5AngularAbsRegularization ε (u y)) (fi ε E))
    (fun ε E=>by rw [neg]; simpa only [neg_mul] using neg_le_neg ((abs_le.mp (price ε E)).2))
  rw [neg] at hi
  exact le_antisymm (neg_nonneg.mp hi) lo

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_a_true_zero_mean_angular_divergence_with_lower_error_has_a_two_sided_weighted_weak_price
#print axioms EMClassification.Tod4.c30rTod5_the_two_sided_conservation_price_pays_exact_weak_solubility_of_the_true_angular_absolute_value