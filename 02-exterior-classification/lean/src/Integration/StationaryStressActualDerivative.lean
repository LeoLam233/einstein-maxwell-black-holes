import integration_tod3.StationaryStressVariation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! True angular derivative of the full inverse-metric complex
stress used by the rotated Einstein equations. Both complex slots
are differentiated via actual real-linear coordinate projections. -/
namespace EMClassification.Tod3.StationaryTransform
open scoped BigOperators
noncomputable section

theorem actual_sourcePair_as_components (G : RInv) (P Q : Two) (b c : Ix) :
    sourcePair G P Q b c =
      ∑ i,∑ j,G i j*((P b i).re*(Q c j).re+(P b i).im*(Q c j).im) := by
  unfold sourcePair
  simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,sub_neg_eq_add,mul_neg]

theorem actual_real_deriv_projection (F : ℝ→ℂ) (t : ℝ) (dF : ℂ)
    (h : HasDerivAt F dF t) :
    HasDerivAt (fun z=>(F z).re) dF.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

theorem actual_imag_deriv_projection (F : ℝ→ℂ) (t : ℝ) (dF : ℂ)
    (h : HasDerivAt F dF t) :
    HasDerivAt (fun z=>(F z).im) dF.im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h

theorem actual_sourcePair_angle_differential
    (G : ℝ→RInv) (P Q : ℝ→Two) (dG : RInv) (dP dQ : Two) (t : ℝ) (b c : Ix)
    (hG : ∀ i j,HasDerivAt (fun z=>G z i j) (dG i j) t)
    (hP : ∀ i j,HasDerivAt (fun z=>P z i j) (dP i j) t)
    (hQ : ∀ i j,HasDerivAt (fun z=>Q z i j) (dQ i j) t) :
    HasDerivAt (fun z=>sourcePair (G z) (P z) (Q z) b c)
      (sourcePair dG (P t) (Q t) b c+sourcePair (G t) dP (Q t) b c+
        sourcePair (G t) (P t) dQ b c) t := by
  let f (i j : Ix) (z : ℝ) := (P z b i).re*(Q z c j).re+(P z b i).im*(Q z c j).im
  let d1 (i j : Ix) := (dP b i).re*(Q t c j).re+(dP b i).im*(Q t c j).im
  let d2 (i j : Ix) := (P t b i).re*(dQ c j).re+(P t b i).im*(dQ c j).im
  have hd (i j : Ix) : HasDerivAt (f i j) (d1 i j+d2 i j) t := by
    have ha := (actual_real_deriv_projection _ t _ (hP b i)).mul
      (actual_real_deriv_projection _ t _ (hQ c j))
    have hb := (actual_imag_deriv_projection _ t _ (hP b i)).mul
      (actual_imag_deriv_projection _ t _ (hQ c j))
    convert ha.add hb using 1
    unfold d1 d2
    ring
  have hds (i j : Ix) : HasDerivAt (fun z=>G z i j*f i j z)
      (dG i j*f i j t+G t i j*(d1 i j+d2 i j)) t :=
    (hG i j).mul (hd i j)
  have hsum0 (i : Ix) := HasDerivAt.fun_sum (fun j (_ : j∈Finset.univ)=>hds i j)
  have hsum := HasDerivAt.fun_sum (fun i (_ : i∈Finset.univ)=>hsum0 i)
  simp only [actual_sourcePair_as_components]
  convert hsum using 1
  unfold f d1 d2
  simp only [mul_add,Finset.sum_add_distrib]
  ring

theorem actual_sourcePair_conformal_derivative (G : RInv) (P Q : Two) (σ : ℝ) (b c : Ix) :
    sourcePair (fun i j=> -σ*G i j) P Q b c =
      -σ*sourcePair G P Q b c := by
  unfold sourcePair
  simp only [mul_assoc,Finset.mul_sum]

theorem actual_angle_stress_both_comoving
    (G : ℝ→RInv) (P₁ P₂ : ℝ→Two) (H K : Two) (β q₁ q₂ : ℂ)
    (a σ t : ℝ) (b c : Ix) (hphase : 2*β.re=σ)
    (hs₁ : sourcePair (G t) (scaleForm q₁ H) (P₁ t) b c=sourcePair (G t) (P₁ t) (scaleForm q₁ H) b c)
    (hs₂ : sourcePair (G t) (scaleForm q₂ H) (P₂ t) b c=sourcePair (G t) (P₂ t) (scaleForm q₂ H) b c)
    (Kshift : addForms (scaleForm (star q₁) (P₁ t)) (scaleForm (star q₂) (P₂ t))=
      scaleForm ((a/2 : ℝ) : ℂ) K)
    (P₂read : P₂ t=scaleForm ((-a/2 : ℝ) : ℂ) H)
    (hG : ∀ i j,HasDerivAt (fun z=>G z i j) (-σ*G t i j) t)
    (h₁ : ∀ i j,HasDerivAt (fun z=>P₁ z i j)
      (addForms (scaleForm β (P₁ t)) (scaleForm ((1/2 : ℝ) : ℂ) (scaleForm q₁ H)) i j) t)
    (h₂ : ∀ i j,HasDerivAt (fun z=>P₂ z i j)
      (addForms (scaleForm β (P₂ t)) (scaleForm ((1/2 : ℝ) : ℂ) (scaleForm q₂ H)) i j) t) :
    HasDerivAt (fun z=>sourcePair (G z) (P₁ z) (P₁ z) b c+sourcePair (G z) (P₂ z) (P₂ z) b c)
      (-sourcePair (G t) K (P₂ t) b c) t := by
  have ha := actual_sourcePair_angle_differential G P₁ P₁ (fun i j=> -σ*G t i j)
      _ _ t b c hG h₁ h₁
  have hb := actual_sourcePair_angle_differential G P₂ P₂ (fun i j=> -σ*G t i j)
      _ _ t b c hG h₂ h₂
  rw [actual_sourcePair_conformal_derivative] at ha hb
  have h := ha.add hb
  change HasDerivAt _ (comovingSourceVariation (G t) (P₁ t) _ σ b c+
    comovingSourceVariation (G t) (P₂ t) _ σ b c) t at h
  rw [actual_comoving_source_both (G t) (P₁ t) (P₂ t) H K β q₁ q₂ a σ b c
    hphase hs₁ hs₂ Kshift P₂read] at h
  exact h

#print axioms actual_sourcePair_angle_differential
#print axioms actual_angle_stress_both_comoving
end
end EMClassification.Tod3.StationaryTransform

