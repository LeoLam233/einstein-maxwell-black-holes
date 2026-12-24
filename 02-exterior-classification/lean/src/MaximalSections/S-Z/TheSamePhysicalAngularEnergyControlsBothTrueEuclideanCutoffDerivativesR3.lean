import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace EMClassification.Tod4
open Set MeasureTheory
open scoped ENNReal
noncomputable section
set_option autoImplicit false

/-- Quantitative Rellich input for an actual two-dimensional screen
patch: its *same* area density and its *same* inverse-metric energy
control the derivatives of the genuinely localized trial scalar. The
cut-off need not be one and its derivatives are charged to the same
scalar area integral. -/
theorem c30rTod5_the_actual_positive_density_and_dual_screen_ellipticity_control_the_two_cutoff_derivatives_on_that_same_patch
    {X:Type*} [MeasurableSpace X] (ν:Measure X)
    (u du₁ du₂ χ dχ₁ dχ₂ density energy D₁ D₂:X→ℝ)
    (δ lmin B P K:ℝ) (dp:0<δ) (lp:0<lmin) (Bp:0≤B)
    (d₀:∀ᵐ x ∂ν,δ≤density x)
    (ell:∀ᵐ x ∂ν,lmin*(du₁ x^2+du₂ x^2)≤energy x)
    (coeff:∀ᵐ x ∂ν,χ x∈Icc (0:ℝ) 1 ∧ |dχ₁ x|≤B ∧ |dχ₂ x|≤B)
    (prod:∀ᵐ x ∂ν,D₁ x=χ x*du₁ x+u x*dχ₁ x ∧ D₂ x=χ x*du₂ x+u x*dχ₂ x)
    (fI:Integrable (fun x=>density x*(u x)^2) ν)
    (eI:Integrable (fun x=>density x*energy x) ν)
    (i₁:Integrable (fun x=>(D₁ x)^2) ν) (i₂:Integrable (fun x=>(D₂ x)^2) ν)
    (inner:(∫ x,density x*(u x)^2 ∂ν)≤K)
    (grad:(∫ x,density x*energy x ∂ν)≤P) :
    (∫ x,(D₁ x)^2 ∂ν)+(∫ x,(D₂ x)^2 ∂ν)≤
      (2/(δ*lmin))*P+(4*B^2/δ)*K := by
  have point: ∀ᵐ x ∂ν,(D₁ x)^2+(D₂ x)^2≤
      (2/(δ*lmin))*(density x*energy x)+(4*B^2/δ)*(density x*(u x)^2) := by
    filter_upwards [d₀,ell,coeff,prod] with x dx ex bx px
    have f (a b:ℝ) : (a+b)^2≤2*a^2+2*b^2 := by nlinarith only [sq_nonneg (a-b)]
    have χ2 : (χ x)^2≤1 := by
      have z:=mul_le_mul bx.1.2 bx.1.2 bx.1.1 (show 0≤(1:ℝ) by norm_num)
      simpa only [pow_two,one_mul] using z
    have w2 (a:ℝ) (ha:|a|≤B) : a^2≤B^2 := by
      rw [←sq_abs a,pow_two,pow_two]
      exact mul_le_mul ha ha (abs_nonneg _) Bp
    have e₀ : 0≤lmin*(du₁ x^2+du₂ x^2) := by positivity
    have en : du₁ x^2+du₂ x^2≤(density x*energy x)/(δ*lmin) := by
      apply (le_div_iff₀ (mul_pos dp lp)).mpr
      have h := mul_le_mul dx ex e₀ (dp.le.trans dx)
      convert h using 1 <;> ring
    have am : (u x)^2≤(density x*(u x)^2)/δ := by
      apply (le_div_iff₀ dp).mpr
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right dx (sq_nonneg (u x))
    have t₁ := mul_le_mul_of_nonneg_right χ2 (sq_nonneg (du₁ x))
    have t₂ := mul_le_mul_of_nonneg_right χ2 (sq_nonneg (du₂ x))
    have b₁ := mul_le_mul_of_nonneg_left (w2 _ bx.2.1) (sq_nonneg (u x))
    have b₂ := mul_le_mul_of_nonneg_left (w2 _ bx.2.2) (sq_nonneg (u x))
    calc
      D₁ x^2+D₂ x^2≤2*(du₁ x^2+du₂ x^2)+4*B^2*(u x)^2 := by
        rw [px.1,px.2]
        nlinarith only [f (χ x*du₁ x) (u x*dχ₁ x), f (χ x*du₂ x) (u x*dχ₂ x),
          t₁,t₂,b₁,b₂]
      _≤2*((density x*energy x)/(δ*lmin))+4*B^2*((density x*(u x)^2)/δ):=
        add_le_add (mul_le_mul_of_nonneg_left en (by norm_num))
          (mul_le_mul_of_nonneg_left am (by positivity))
      _=_:=by ring
  have ei : Integrable (fun x=>(2/(δ*lmin))*(density x*energy x)) ν := eI.const_mul _
  have fi : Integrable (fun x=>(4*B^2/δ)*(density x*(u x)^2)) ν := fI.const_mul _
  have h := integral_mono_ae (i₁.add i₂) (ei.add fi) point
  change (∫ x,(D₁ x)^2+(D₂ x)^2 ∂ν)≤
    (∫ x,(2/(δ*lmin))*(density x*energy x)+(4*B^2/δ)*(density x*(u x)^2) ∂ν) at h
  rw [integral_add i₁ i₂,integral_add ei fi,integral_const_mul,integral_const_mul] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left grad (by positivity))
    (mul_le_mul_of_nonneg_left inner (by positivity)))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_positive_density_and_dual_screen_ellipticity_control_the_two_cutoff_derivatives_on_that_same_patch