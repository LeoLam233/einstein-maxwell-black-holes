import Mathlib.Analysis.Distribution.Distribution

/-! Real weak coordinate derivatives of the C30R spinor coefficients.
Testing is against actual smooth compactly supported chart functions.
Local multiplication produces a genuine global L¹ weak derivative,
including the derivative of the cutoff, rather than treating the
local representative or its derivatives as smooth. -/
namespace EMClassification.Tod3.SpinWeak

open Set Function MeasureTheory TopologicalSpace
open scoped ContDiff Distributions BigOperators
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} {Ω : Opens E}

def SmoothLocalTest (Ω : Opens E) (p : E→ℝ) : Prop :=
  ContDiff ℝ ∞ p ∧ HasCompactSupport p ∧ tsupport p ⊆ Ω

def chartDirectional (v : E) (p : E→ℝ) (x : E) : ℝ :=
  fderiv ℝ p x v

def TestedWeakDerivative (μ : Measure E) (Ω : Opens E) (v : E) (f g : E→ℝ) : Prop :=
  ∀ p,SmoothLocalTest Ω p →
    (∫ x,p x*g x ∂μ)=-(∫ x,chartDirectional v p x*f x ∂μ)

theorem SmoothLocalTest.integrable_mul {p f : E→ℝ} (hp : SmoothLocalTest Ω p)
    (hf : LocallyIntegrableOn f Ω μ) :
    Integrable (fun x=>p x*f x) μ := by
  let ψ : 𝓓(Ω, ℝ) := ⟨p,hp.1,hp.2.1,hp.2.2⟩
  change Integrable (fun x=>ψ x • f x) μ
  exact ψ.integrable_smul hf

omit [MeasurableSpace E] [BorelSpace E] in
theorem SmoothLocalTest.directional {p : E→ℝ} (hp : SmoothLocalTest Ω p) (v : E) :
    SmoothLocalTest Ω (chartDirectional v p) :=
  ⟨(hp.1.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const, hp.2.1.fderiv_apply ℝ v,
    (tsupport_fderiv_apply_subset ℝ v).trans hp.2.2⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem SmoothLocalTest.mul_right {p a : E→ℝ} (hp : SmoothLocalTest Ω p)
    (ha : ContDiff ℝ ∞ a) :
    SmoothLocalTest Ω (fun x=>p x*a x) := by
  have sub : tsupport (fun x=>p x*a x) ⊆ tsupport p := tsupport_mul_subset_left
  exact ⟨hp.1.mul ha,hp.2.1.of_isClosed_subset (isClosed_tsupport _) sub,sub.trans hp.2.2⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem SmoothLocalTest.mul_left {p a : E→ℝ} (hp : SmoothLocalTest Ω p)
    (ha : ContDiff ℝ ∞ a) :
    SmoothLocalTest Ω (fun x=>a x*p x) := by
  simpa only [mul_comm] using hp.mul_right ha

omit [MeasurableSpace E] [BorelSpace E] in
theorem chartDirectional_mul (v : E) {p q : E→ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (x : E) :
    chartDirectional v (fun y=>p y*q y) x =
      chartDirectional v p x*q x+p x*chartDirectional v q x := by
  change fderiv ℝ (p*q) x v=_ 
  rw [fderiv_mul (hp.differentiable (by simp) x) (hq.differentiable (by simp) x)]
  simp only [add_apply,smul_apply,smul_eq_mul,chartDirectional]
  ring

theorem tested_localized_weakDerivative
    {u g χ : E→ℝ} (v : E) (u₁ : LocallyIntegrableOn u Ω μ) (g₁ : LocallyIntegrableOn g Ω μ)
    (χs : SmoothLocalTest Ω χ) (h : TestedWeakDerivative μ Ω v u g) :
    Integrable (fun x=>χ x*u x) μ ∧
    Integrable (fun x=>χ x*g x+chartDirectional v χ x*u x) μ ∧
    TestedWeakDerivative μ ⊤ v (fun x=>χ x*u x) (fun x=>χ x*g x+chartDirectional v χ x*u x) := by
  have dχ := χs.directional v
  refine ⟨χs.integrable_mul u₁,(χs.integrable_mul g₁).add (dχ.integrable_mul u₁),?_⟩
  intro p hp
  have χp := χs.mul_left hp.1
  have dχp := dχ.mul_left hp.1
  have χdp := χs.mul_left (hp.directional v).1
  have G := h _ χp
  have e (x : E) : chartDirectional v (fun y=>p y*χ y) x*u x =
      (chartDirectional v p x*χ x)*u x+(p x*chartDirectional v χ x)*u x := by
    rw [chartDirectional_mul v hp.1 χs.1]
    ring
  simp_rw [e] at G
  rw [integral_add (χdp.integrable_mul u₁) (dχp.integrable_mul u₁)] at G
  simp only [mul_add,←mul_assoc]
  rw [integral_add (χp.integrable_mul g₁) (dχp.integrable_mul u₁),G]
  ring

omit [BorelSpace E] in
theorem TestedWeakDerivative.congr
    {u u' g g' : E→ℝ} {v : E} (D : TestedWeakDerivative μ Ω v u g)
    (hu : u=ᵐ[μ] u') (hg : g=ᵐ[μ] g') :
    TestedWeakDerivative μ Ω v u' g' := by
  intro p hp
  have a : (∫ x,p x*g' x ∂μ)=(∫ x,p x*g x ∂μ) :=
    integral_congr_ae (hg.symm.mono (fun x hx=>congrArg (fun a : ℝ=>p x*a) hx))
  have b : (∫ x,chartDirectional v p x*u' x ∂μ)=(∫ x,chartDirectional v p x*u x ∂μ) :=
    integral_congr_ae (hu.symm.mono (fun x hx=>congrArg (fun a : ℝ=>chartDirectional v p x*a) hx))
  rw [a,b]
  exact D p hp

#print axioms tested_localized_weakDerivative
#print axioms TestedWeakDerivative.congr
end
end EMClassification.Tod3.SpinWeak

