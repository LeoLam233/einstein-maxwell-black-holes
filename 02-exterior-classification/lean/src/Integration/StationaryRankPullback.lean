import integration_tod3.StationaryMaxwellExteriorCore

/-! The pullback in C30R §5 is a pointwise rank-one map on tangent
vectors; it is not being replaced by a coordinate diffeomorphism.
These identities use exactly its components in both real-time slots. -/
namespace EMClassification.Tod3.StationaryTransform
open scoped BigOperators
noncomputable section

def rankAxis (T w : One) (D : ℂ) (a i : Ix) : ℂ :=
  (if a=i then 1 else 0)+T a*(w i/D)

def pullActualTwo (A : Two) (Z : Two) (i j : Ix) : ℂ :=
  ∑ a,∑ b,A a i*A b j*Z a b

def doubleInterior (T : One) (Z : Two) : ℂ := ∑ a,∑ b,T a*T b*Z a b

theorem actual_double_interior_zero (T : One) (Z : Two) (hs : skew Z) :
    doubleInterior T Z=0 := by
  have h : doubleInterior T Z= -doubleInterior T Z := calc
    _ = ∑ b,∑ a,T a*T b*Z a b := Finset.sum_comm
    _ = ∑ b,∑ a,-(T b*T a*Z b a) := by
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro a _
      rw [hs a b]
      ring
    _ = _ := by simp only [doubleInterior,Finset.sum_neg_distrib]
  linear_combination (1/2 : ℂ)*h

theorem actual_contracted_self (T : One) (Z : Two) (hs : skew Z) :
    (∑ a,T a*iTwo T Z a)=0 := by
  have h : (∑ a,T a*iTwo T Z a) = -doubleInterior T Z := by
    unfold iTwo doubleInterior
    simp only [Finset.mul_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [hs b a]
    ring
  rw [h,actual_double_interior_zero T Z hs,neg_zero]

theorem actual_rank_column_one (w : One) (T : One) (D : ℂ) (Z : Two) (a j : Ix) :
    (∑ b,rankAxis T w D b j*Z a b)=Z a j+(w j/D)*(∑ b,T b*Z a b) := by
  unfold rankAxis
  simp only [add_mul,Finset.sum_add_distrib,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem actual_rank_pull_two_expand (w T : One) (D : ℂ) (Z : Two) (hs : skew Z) (i j : Ix) :
    pullActualTwo (rankAxis T w D) Z i j =
      Z i j+(w i/D)*iTwo T Z j-(w j/D)*iTwo T Z i := by
  have s (a : Ix) : (∑ b,T b*Z a b)= -iTwo T Z a := by
    simp only [iTwo,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro b _
    rw [hs a b,mul_neg]
  have e (a : Ix) : (∑ b,rankAxis T w D a i*rankAxis T w D b j*Z a b)=
      rankAxis T w D a i*(∑ b,rankAxis T w D b j*Z a b) := by
    simp only [Finset.mul_sum,mul_assoc]
  unfold pullActualTwo
  simp only [e,actual_rank_column_one,s,mul_neg,←sub_eq_add_neg,mul_sub,Finset.sum_sub_distrib]
  have L : (∑ a,rankAxis T w D a i*Z a j)=Z i j+(w i/D)*iTwo T Z j := by
    unfold rankAxis iTwo
    simp only [add_mul,Finset.sum_add_distrib,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro a _; ring
  have dz : (∑ a,T a*iTwo T Z a)=0 := by
    exact actual_contracted_self T Z hs
  have R : (∑ a,rankAxis T w D a i*(w j/D*iTwo T Z a))=(w j/D)*iTwo T Z i := calc
    _ = (w j/D)* ∑ a,rankAxis T w D a i*iTwo T Z a := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _; ring
    _ = (w j/D)*(iTwo T Z i+(w i/D)*∑ a,T a*iTwo T Z a) := by
      congr 1
      unfold rankAxis
      simp only [add_mul,Finset.sum_add_distrib,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
        Finset.mem_univ,ite_true,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl; intro a _; ring
    _ = _ := by rw [dz,mul_zero,add_zero]
  rw [L,R]

theorem actual_rank_newField (χ χbar D : ℂ) (w T p : One) (Z : Two)
    (D0 : D≠0) (Dread : D=χbar*χ) (hs : skew Z)
    (con : ∀ i,iTwo T Z i=χ*p i) (i j : Ix) :
    χbar*pullActualTwo (rankAxis T w D) Z i j=newField χbar Z w p i j := by
  rw [actual_rank_pull_two_expand w T D Z hs,con j,con i]
  unfold newField wedge11
  field_simp [D0]
  linear_combination (w i*p j-w j*p i)*Dread.symm

theorem actual_newField_potential (χ χbar D : ℂ) (w T p : One) (Z : Two)
    (χ0 : χ≠0) (Dread : D=χbar*χ) (hs : skew Z)
    (wt : (∑ a,T a*w a)=1-D) (con : ∀ i,iTwo T Z i=χ*p i) :
    iTwo T (newField χbar Z w p)=p := by
  have P0 : (∑ a,T a*p a)=0 := by
    have h : χ*(∑ a,T a*p a)=0 := calc
      _ = ∑ a,T a*iTwo T Z a := by
        simp only [con,Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _; ring
      _ = _ := by
        exact actual_contracted_self T Z hs
    exact (mul_eq_zero.mp h).resolve_left χ0
  funext i
  have H : iTwo T (newField χbar Z w p) i =
      χbar*iTwo T Z i+(∑ a,T a*w a)*p i-w i*(∑ a,T a*p a) := by
    unfold iTwo newField wedge11
    simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro a _; ring
  rw [H,wt,P0,con i,Dread]
  ring

#print axioms actual_double_interior_zero
#print axioms actual_rank_pull_two_expand
#print axioms actual_rank_newField
#print axioms actual_newField_potential
end
end EMClassification.Tod3.StationaryTransform

