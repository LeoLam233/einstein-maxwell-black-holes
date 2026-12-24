import EINSTEIN_MAXWELL
import Mathlib.Tactic.FinCases

/-! The actual coordinate volume symbol of EINSTEIN_MAXWELL is an
alternating four-form under an arbitrary real matrix. This determinant
argument also covers singular matrices and repeated frame indices. -/
namespace EMClassification.Tod3.StationaryTransform
open scoped BigOperators
noncomputable section
abbrev RM4 := Matrix Ix4 Ix4 ℝ
private abbrev Perm4 := Equiv.Perm Ix4

def fourColumns (i j k l : Ix4) : Ix4→Ix4 := ![i,j,k,l]
def sampledColumns (J : RM4) (i j k l : Ix4) : RM4 :=
  J.submatrix id (fourColumns i j k l)

private theorem sum_permutation_four (f : Perm4→Ix4→Ix4→Ix4→Ix4→ℝ) :
    (∑ a,∑ b,∑ c,∑ d,∑ p,f p a b c d) =
      ∑ p,∑ a,∑ b,∑ c,∑ d,f p a b c d := by
  calc
    _ = ∑ a,∑ b,∑ c,∑ p,∑ d,f p a b c d := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro c _
      exact Finset.sum_comm
    _ = ∑ a,∑ b,∑ p,∑ c,∑ d,f p a b c d := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      exact Finset.sum_comm
    _ = ∑ a,∑ p,∑ b,∑ c,∑ d,f p a b c d := by
      apply Finset.sum_congr rfl; intro a _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

private def signedVolumeTerm (J : RM4) (i j k l : Ix4)
    (p : Perm4) (a b c d : Ix4) : ℝ :=
  (if p 0=a ∧ p 1=b ∧ p 2=c ∧ p 3=d
    then ((Equiv.Perm.sign p : ℤ) : ℝ) else 0) *
  J a i*J b j*J c k*J d l

private theorem signedVolumeTerm_pick (J : RM4) (i j k l : Ix4) (p : Perm4) :
    (∑ a,∑ b,∑ c,∑ d,signedVolumeTerm J i j k l p a b c d) =
      ((Equiv.Perm.sign p : ℤ) : ℝ)*J (p 0) i*J (p 1) j*J (p 2) k*J (p 3) l := by
  have ec (a b c : Ix4) :
      (∑ d,signedVolumeTerm J i j k l p a b c d) =
      if p 0=a ∧ p 1=b ∧ p 2=c then
        ((Equiv.Perm.sign p : ℤ) : ℝ)*J a i*J b j*J c k*J (p 3) l else 0 := by
    by_cases h0 : p 0=a <;> by_cases h1 : p 1=b <;> by_cases h2 : p 2=c <;>
      simp [signedVolumeTerm,h0,h1,h2,ite_mul,Finset.sum_ite_eq]
  have eb (a b : Ix4) :
      (∑ c,if p 0=a ∧ p 1=b ∧ p 2=c then
        ((Equiv.Perm.sign p : ℤ) : ℝ)*J a i*J b j*J c k*J (p 3) l else 0) =
      if p 0=a ∧ p 1=b then
        ((Equiv.Perm.sign p : ℤ) : ℝ)*J a i*J b j*J (p 2) k*J (p 3) l else 0 := by
    by_cases h0 : p 0=a <;> by_cases h1 : p 1=b <;> simp [h0,h1,Finset.sum_ite_eq]
  have ea (a : Ix4) :
      (∑ b,if p 0=a ∧ p 1=b then
        ((Equiv.Perm.sign p : ℤ) : ℝ)*J a i*J b j*J (p 2) k*J (p 3) l else 0) =
      if p 0=a then
        ((Equiv.Perm.sign p : ℤ) : ℝ)*J a i*J (p 1) j*J (p 2) k*J (p 3) l else 0 := by
    by_cases h0 : p 0=a <;> simp [h0,Finset.sum_ite_eq]
  simp_rw [ec,eb,ea]
  simp [Finset.sum_ite_eq]

theorem actual_volume_determinant (J : RM4) (i j k l : Ix4) :
    (∑ a,∑ b,∑ c,∑ d,leviCivita a b c d*J a i*J b j*J c k*J d l) =
      (sampledColumns J i j k l).det := by
  unfold leviCivita
  simp only [Finset.sum_mul]
  change (∑ a,∑ b,∑ c,∑ d,∑ p,signedVolumeTerm J i j k l p a b c d) = _
  rw [sum_permutation_four,Matrix.det_apply']
  apply Finset.sum_congr rfl; intro p _
  rw [signedVolumeTerm_pick]
  simp [sampledColumns,fourColumns,Fin.prod_univ_succ,mul_assoc]

theorem actual_sampled_identity (J : RM4) (i j k l : Ix4) :
    sampledColumns J i j k l = J*sampledColumns 1 i j k l := by
  classical
  ext a b
  unfold sampledColumns
  simp only [Matrix.mul_apply,Matrix.submatrix_apply,id_eq,Matrix.one_apply,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem actual_leviCivita_sampled_identity (i j k l : Ix4) :
    (sampledColumns 1 i j k l).det=leviCivita i j k l := by
  rw [←actual_volume_determinant 1 i j k l]
  simp [Matrix.one_apply, mul_ite,Finset.sum_ite_eq']

theorem actual_leviCivita_pullback (J : RM4) (i j k l : Ix4) :
    (∑ a,∑ b,∑ c,∑ d,leviCivita a b c d*J a i*J b j*J c k*J d l) =
      J.det*leviCivita i j k l := by
  rw [actual_volume_determinant,actual_sampled_identity,Matrix.det_mul,actual_leviCivita_sampled_identity]

#print axioms actual_volume_determinant
#print axioms actual_sampled_identity
#print axioms actual_leviCivita_sampled_identity
#print axioms actual_leviCivita_pullback
end
end EMClassification.Tod3.StationaryTransform

