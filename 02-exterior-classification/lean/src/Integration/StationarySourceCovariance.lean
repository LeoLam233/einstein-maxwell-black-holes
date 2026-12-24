import integration_tod3.StationaryStressActualDerivative
import integration_tod3.StationaryHodgeComplex
import Mathlib.Tactic.NoncommRing

/-! Covariance of the polarized Hermitian Maxwell source, with the
same real inverse metric and both actual complex form slots. The
connection with the production real stress follows by the normal
Lorentz readout, rather than replacing the physical stress term. -/
namespace EMClassification.Tod3.StationaryTransform
open scoped BigOperators
noncomputable section

def complexReMatrix (P : Two) : R4 := Matrix.of (fun a b=>(P a b).re)
def complexImMatrix (P : Two) : R4 := Matrix.of (fun a b=>(P a b).im)

def sourcePairMatrix (G : R4) (P Q : Two) : R4 :=
  complexReMatrix P*G*(complexReMatrix Q).transpose+
    complexImMatrix P*G*(complexImMatrix Q).transpose

theorem actual_sourcePairMatrix_read (G : R4) (P Q : Two) (i j : Ix) :
    sourcePairMatrix G P Q i j=sourcePair G P Q i j := by
  have heq := actual_sourcePair_as_components (fun a b=>G a b) P Q i j
  change sourcePairMatrix G P Q i j=sourcePair (fun a b=>G a b) P Q i j
  rw [heq]
  unfold sourcePairMatrix
  simp only [Matrix.mul_apply,Matrix.add_apply,Matrix.transpose_apply,Finset.sum_mul,
    complexReMatrix,complexImMatrix,Matrix.of_apply,mul_add,Finset.sum_add_distrib]
  have he (p q : Ix→Ix→ℝ) :
      (∑ b,∑ a,p i a*G a b*q j b)=(∑ a,∑ b,G a b*(p i a*q j b)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    ring
  exact congrArg₂ (·+·) (he (fun a b=>(P a b).re) (fun a b=>(Q a b).re))
    (he (fun a b=>(P a b).im) (fun a b=>(Q a b).im))

theorem actual_complexReMatrix_pull (J : R4) (P : Two) :
    complexReMatrix (pullActualTwo (fun a i=>(J a i:ℂ)) P) =
      J.transpose*complexReMatrix P*J := by
  ext i j
  exact actual_rank_complex_as_real_Pull J P i j

theorem actual_complexImMatrix_pull (J : R4) (P : Two) :
    complexImMatrix (pullActualTwo (fun a i=>(J a i:ℂ)) P) =
      J.transpose*complexImMatrix P*J := by
  ext i j
  exact actual_rank_complex_as_imag_Pull J P i j

theorem actual_Hermitian_covariance
    (G G' J : R4) (P Q : Two) (h : J*G'*J.transpose=G) :
    sourcePairMatrix G' (pullActualTwo (fun a i=>(J a i:ℂ)) P)
      (pullActualTwo (fun a i=>(J a i:ℂ)) Q) =
      J.transpose*sourcePairMatrix G P Q*J := by
  unfold sourcePairMatrix
  rw [actual_complexReMatrix_pull,actual_complexReMatrix_pull,
    actual_complexImMatrix_pull,actual_complexImMatrix_pull]
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose]
  calc
    _ = J.transpose*(complexReMatrix P*(J*G'*J.transpose)*(complexReMatrix Q).transpose+
      complexImMatrix P*(J*G'*J.transpose)*(complexImMatrix Q).transpose)*J := by noncomm_ring
    _ = _ := by rw [h]

theorem actual_Hermitian_diagonal_read (P Q : Two) (b c : Ix) :
    sourcePair (Matrix.diagonal lorentzSign) P Q b c=HermitianStress P Q b c := by
  classical
  unfold sourcePair HermitianStress
  simp [Matrix.diagonal_apply,ite_mul]

#print axioms actual_sourcePairMatrix_read
#print axioms actual_Hermitian_covariance
#print axioms actual_Hermitian_diagonal_read
end
end EMClassification.Tod3.StationaryTransform

