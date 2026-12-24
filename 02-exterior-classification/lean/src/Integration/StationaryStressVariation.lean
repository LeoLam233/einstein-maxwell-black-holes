import integration_tod3.StationaryActualDualAlgebra

/-! C30R L3126–3145. Comoving derivative of the actual complex
Einstein--Maxwell source for both fields. The diagonal normalization
is not assumed for this derivative; G is the full inverse metric.
The phase trace is canceled against the inverse-metric derivative
before the two mixed terms are combined. -/
namespace EMClassification.Tod3.StationaryTransform
open scoped BigOperators
noncomputable section

abbrev RInv := Ix→Ix→ℝ

def scaleForm (z : ℂ) (P : Two) : Two := fun i j=>z*P i j
def addForms (P Q : Two) : Two := fun i j=>P i j+Q i j

def sourcePair (G : RInv) (P Q : Two) (b c : Ix) : ℝ :=
  ∑ i,∑ j,G i j*(P b i*star (Q c j)).re

theorem sourcePair_add_left (G : RInv) (P R Q : Two) (b c : Ix) :
    sourcePair G (addForms P R) Q b c=sourcePair G P Q b c+sourcePair G R Q b c := by
  unfold sourcePair addForms
  simp only [add_mul,Complex.add_re,mul_add,Finset.sum_add_distrib]

theorem sourcePair_add_right (G : RInv) (P Q R : Two) (b c : Ix) :
    sourcePair G P (addForms Q R) b c=sourcePair G P Q b c+sourcePair G P R b c := by
  unfold sourcePair addForms
  simp only [star_add,mul_add,Complex.add_re,Finset.sum_add_distrib]

theorem actual_sourcePair_transfer (G : RInv) (P Q : Two) (q : ℂ) (b c : Ix) :
    sourcePair G P (scaleForm q Q) b c=sourcePair G (scaleForm (star q) P) Q b c := by
  unfold sourcePair scaleForm
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [star_mul]
  congr 2
  ring

theorem actual_sourcePair_realScale_left (G : RInv) (P Q : Two) (q : ℝ) (b c : Ix) :
    sourcePair G (scaleForm (q:ℂ) P) Q b c=q*sourcePair G P Q b c := by
  unfold sourcePair scaleForm
  simp only [Finset.mul_sum,mul_assoc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

theorem actual_sourcePair_realScale_right (G : RInv) (P Q : Two) (q : ℝ) (b c : Ix) :
    sourcePair G P (scaleForm (q:ℂ) Q) b c=q*sourcePair G P Q b c := by
  rw [actual_sourcePair_transfer]
  have eq : star (q:ℂ) = (q:ℂ) := by simp
  rw [eq,actual_sourcePair_realScale_left]

theorem actual_sourcePair_phase_cancel (G : RInv) (P : Two) (β : ℂ) (b c : Ix) :
    sourcePair G (scaleForm β P) P b c+sourcePair G P (scaleForm β P) b c=
      2*β.re*sourcePair G P P b c := by
  rw [actual_sourcePair_transfer]
  have h : addForms (scaleForm β P) (scaleForm (star β) P) =
      scaleForm ((2*β.re : ℝ) : ℂ) P := by
    funext i j
    have eq : β+star β = ((2*β.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im,two_mul]
    unfold addForms scaleForm
    rw [←add_mul,eq]
  rw [←sourcePair_add_left,h,actual_sourcePair_realScale_left]

def comovingSourceVariation (G : RInv) (P δP : Two) (σ : ℝ) (b c : Ix) : ℝ :=
  -σ*sourcePair G P P b c+sourcePair G δP P b c+sourcePair G P δP b c

theorem actual_comoving_source_single (G : RInv) (P H : Two) (β q : ℂ)
    (σ : ℝ) (b c : Ix) (hphase : 2*β.re=σ)
    (hsymm : sourcePair G (scaleForm q H) P b c=sourcePair G P (scaleForm q H) b c) :
    comovingSourceVariation G P
      (addForms (scaleForm β P) (scaleForm ((1/2 : ℝ) : ℂ) (scaleForm q H))) σ b c =
      sourcePair G (scaleForm (star q) P) H b c := by
  have R := actual_sourcePair_phase_cancel G P β b c
  rw [hphase] at R
  unfold comovingSourceVariation
  rw [sourcePair_add_left,sourcePair_add_right,actual_sourcePair_realScale_left,
    actual_sourcePair_realScale_right,hsymm]
  rw [actual_sourcePair_transfer G P H q b c]
  linear_combination R

theorem actual_comoving_source_both (G : RInv) (P₁ P₂ H K : Two)
    (β q₁ q₂ : ℂ) (a σ : ℝ) (b c : Ix) (hphase : 2*β.re=σ)
    (hs₁ : sourcePair G (scaleForm q₁ H) P₁ b c=sourcePair G P₁ (scaleForm q₁ H) b c)
    (hs₂ : sourcePair G (scaleForm q₂ H) P₂ b c=sourcePair G P₂ (scaleForm q₂ H) b c)
    (Kshift : addForms (scaleForm (star q₁) P₁) (scaleForm (star q₂) P₂)=scaleForm ((a/2 : ℝ) : ℂ) K)
    (P₂read : P₂=scaleForm ((-a/2 : ℝ) : ℂ) H) :
    comovingSourceVariation G P₁
      (addForms (scaleForm β P₁) (scaleForm ((1/2 : ℝ) : ℂ) (scaleForm q₁ H))) σ b c+
    comovingSourceVariation G P₂
      (addForms (scaleForm β P₂) (scaleForm ((1/2 : ℝ) : ℂ) (scaleForm q₂ H))) σ b c
      = -sourcePair G K P₂ b c := by
  rw [actual_comoving_source_single G P₁ H β q₁ σ b c hphase hs₁,
    actual_comoving_source_single G P₂ H β q₂ σ b c hphase hs₂,
    ←sourcePair_add_left,Kshift,actual_sourcePair_realScale_left,P₂read,
    actual_sourcePair_realScale_right]
  ring

#print axioms actual_sourcePair_transfer
#print axioms actual_sourcePair_phase_cancel
#print axioms actual_comoving_source_single
#print axioms actual_comoving_source_both
end
end EMClassification.Tod3.StationaryTransform

