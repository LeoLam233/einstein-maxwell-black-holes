import integration_tod3.StationaryRationalJetOn
import integration_tod3.StationaryPhysicalThetaReality

/-! The common real denominator also controls the actual real
and imaginary parts of the transformed Maxwell forms. Complex
division by χ is implemented as conjugate χ divided by D, so
the Ricci continuation has only the original pole set. -/
namespace EMClassification.Tod3.StationaryTransform
open scoped BigOperators ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def ComplexRationalJetOn (D : JetPoly E) (U : Set E) (n : ℕ∞ω) (f : E→ℝ→ℂ) : Prop :=
  RationalJetOn D U n (fun x s=>(f x s).re) ∧ RationalJetOn D U n (fun x s=>(f x s).im)

theorem actual_complexRatJetOn_chart (D : JetPoly E) (U : Set E) (n : ℕ∞ω) (f : E→ℂ)
    (hf : ∀ x∈U,ContDiffAt ℝ n f x) :
    ComplexRationalJetOn D U n (fun x _=>f x) := by
  exact ⟨actual_ratJetOn_chart D U n (fun x=>(f x).re)
    (fun x hx=>Complex.reCLM.contDiff.contDiffAt.comp x (hf x hx)),
    actual_ratJetOn_chart D U n (fun x=>(f x).im)
    (fun x hx=>Complex.imCLM.contDiff.contDiffAt.comp x (hf x hx))⟩

theorem actual_complexRatJetOn_real (D : JetPoly E) (U : Set E) (n : ℕ∞ω) (f : E→ℝ→ℝ)
    (hf : RationalJetOn D U n f) :
    ComplexRationalJetOn D U n (fun x s=>(f x s:ℂ)) :=
  ⟨hf,actual_ratJetOn_const D U n 0⟩

theorem actual_complexRatJetOn_add (D : JetPoly E) (U : Set E) (n : ℕ∞ω)
    {f g : E→ℝ→ℂ} (hf : ComplexRationalJetOn D U n f) (hg : ComplexRationalJetOn D U n g) :
    ComplexRationalJetOn D U n (fun x s=>f x s+g x s) :=
  ⟨actual_ratJetOn_add D U n hf.1 hg.1,actual_ratJetOn_add D U n hf.2 hg.2⟩

theorem actual_complexRatJetOn_sub (D : JetPoly E) (U : Set E) (n : ℕ∞ω)
    {f g : E→ℝ→ℂ} (hf : ComplexRationalJetOn D U n f) (hg : ComplexRationalJetOn D U n g) :
    ComplexRationalJetOn D U n (fun x s=>f x s-g x s) :=
  ⟨actual_ratJetOn_sub D U n hf.1 hg.1,actual_ratJetOn_sub D U n hf.2 hg.2⟩

theorem actual_complexRatJetOn_mul (D : JetPoly E) (U : Set E) (n : ℕ∞ω)
    {f g : E→ℝ→ℂ} (hf : ComplexRationalJetOn D U n f) (hg : ComplexRationalJetOn D U n g) :
    ComplexRationalJetOn D U n (fun x s=>f x s*g x s) :=
  ⟨actual_ratJetOn_sub D U n (actual_ratJetOn_mul D U n hf.1 hg.1) (actual_ratJetOn_mul D U n hf.2 hg.2),
    actual_ratJetOn_add D U n (actual_ratJetOn_mul D U n hf.1 hg.2) (actual_ratJetOn_mul D U n hf.2 hg.1)⟩

theorem actual_complexRatJetOn_conj (D : JetPoly E) (U : Set E) (n : ℕ∞ω)
    {f : E→ℝ→ℂ} (hf : ComplexRationalJetOn D U n f) :
    ComplexRationalJetOn D U n (fun x s=>star (f x s)) :=
  ⟨hf.1,actual_ratJetOn_neg D U n hf.2⟩

theorem actual_complexRatJetOn_sum {J : Type*} (D : JetPoly E) (U : Set E) (n : ℕ∞ω)
    (I : Finset J) (f : J→E→ℝ→ℂ) (hf : ∀ i∈I,ComplexRationalJetOn D U n (f i)) :
    ComplexRationalJetOn D U n (fun x s=>∑ i∈I,f i x s) := by
  change RationalJetOn D U n (fun x s=>(∑ i∈I,f i x s).re) ∧
    RationalJetOn D U n (fun x s=>(∑ i∈I,f i x s).im)
  simp only [Complex.re_sum,Complex.im_sum]
  exact ⟨actual_ratJetOn_sum D U n I _ (fun i hi=>(hf i hi).1),
    actual_ratJetOn_sum D U n I _ (fun i hi=>(hf i hi).2)⟩

theorem actual_complexRatJetOn_denInv (D : JetPoly E) (U : Set E) (n : ℕ∞ω)
    (χ : E→ℝ→ℂ) (hχ : ComplexRationalJetOn D U n χ)
    (hD : ∀ x∈U,∀ s,(D.eval x s:ℂ)=star (χ x s)*χ x s) :
    ComplexRationalJetOn D U n (fun x s=>(χ x s)⁻¹) := by
  have H := actual_complexRatJetOn_mul D U n (actual_complexRatJetOn_conj D U n hχ)
    (actual_complexRatJetOn_real D U n _ (actual_ratJetOn_denInv D U n))
  have eq (x : E) (hx : x∈U) (s : ℝ) (hs : D.eval x s≠0) :
      star (χ x s)*((D.eval x s)⁻¹ : ℝ)= (χ x s)⁻¹ := by
    have hD0 : (D.eval x s:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hs
    have hc : χ x s≠0 := by intro h; apply hD0; rw [hD x hx s,h,mul_zero]
    rw [Complex.ofReal_inv]
    field_simp
    exact (hD x hx s).symm
  exact ⟨actual_ratJetOn_congr D U n H.1 (fun x hx s hs=>congrArg Complex.re (eq x hx s hs)),
    actual_ratJetOn_congr D U n H.2 (fun x hx s hs=>congrArg Complex.im (eq x hx s hs))⟩

#print axioms actual_complexRatJetOn_mul
#print axioms actual_complexRatJetOn_sum
#print axioms actual_complexRatJetOn_denInv
end
end EMClassification.Tod3.StationaryTransform

