import TOD4_HORIZONTAL_CONTACT_ELIMINATION_R2
import TOD4_CONTACT_COERCIVITY_NEIGHBORHOOD_R2

/-! Multiplication by the positive N r turns the contact zero
quadratic into a polynomial in the original coefficients. This
avoids both division and normalized rotation in the continuity step. -/
namespace EMClassification.Tod4
open Set Filter Function Tod3.PairedGeometry
open scoped Topology BigOperators
noncomputable section

def contactScaledElectric (N m b : ℝ) (X c P B KX : V3) : V3 :=
  (-(N*(1+m))) • P-N • KX-(N*b) • B+(m^2-N^2/2) • cross3 X c

def contactWeightedZeroJ (N m r p j b : ℝ) (X : V3) (K : M3) (c E₁ B₁ : V3) : ℝ :=
  let P := pRaw p j E₁ B₁
  let B := contactEliminatedB m p j c E₁ B₁
  let E := contactScaledElectric N m b X c P B (matrixAt K X)
  N*r*(matrixSq K+(m^2-N^2/2)*sq3 c+sq3 B+(1+m)*(sq3 E₁+sq3 B₁)-sq3 P) +
    (2*m*r)*dot3 X (cross3 E₁ B₁)-2*dot3 E P

theorem contactWeightedZeroJ_read (N m r p j b : ℝ) (X : V3) (K : M3) (c E₁ B₁ : V3)
    (hN : N≠0) (hr : r≠0) :
    N*r*contactZeroJ N m r p j b X K c E₁ B₁ =
      contactWeightedZeroJ N m r p j b X K c E₁ B₁ := by
  let P := pRaw p j E₁ B₁
  let B := contactEliminatedB m p j c E₁ B₁
  let E := contactZeroE N m r b X c P B (matrixAt K X)
  have hE : (N*r) • E = contactScaledElectric N m b X c P B (matrixAt K X) := by
    rw [mul_smul,show r • E=contactErhs N m b X c P B (matrixAt K X) from
      contactZeroE_read N m r b X c P B (matrixAt K X) hr]
    funext k
    simp only [contactErhs,contactScaledElectric,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
    field_simp
  have hD : dot3 ((N*r) • E) P = N*r*dot3 E P := by
    simp only [dot3,Pi.smul_apply,smul_eq_mul]
    ring
  have hz : N*r*(2*m/N)=2*m*r := by field_simp
  unfold contactZeroJ contactWeightedZeroJ
  change N*r*contactJActual N m _ _ _ c E B P = _
  unfold contactJActual
  dsimp only
  change _ = N*r*(matrixSq K+(m^2-N^2/2)*sq3 c+sq3 B+(1+m)*(sq3 E₁+sq3 B₁)-sq3 P)+
    (2*m*r)*dot3 X (cross3 E₁ B₁)-2*dot3 (contactScaledElectric N m b X c P B (matrixAt K X)) P
  rw [←hE,hD]
  linear_combination (dot3 X (cross3 E₁ B₁))*hz

abbrev ContactUnknown := M3×V3×V3×V3
abbrev ContactCoeff := ℝ×ℝ×ℝ×ℝ×ℝ×ℝ×V3

def weightedContactQuadratic (z : ContactCoeff) (s : ContactUnknown) : ℝ :=
  contactWeightedZeroJ z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1
    z.2.2.2.2.2.2 s.1 s.2.1 s.2.2.1 s.2.2.2

def contactUnknownTracefree : Set ContactUnknown :=
  {S | (∀ i j,S.1 i j=S.1 j i) ∧ S.1 0 0+S.1 1 1+S.1 2 2=0}

theorem weightedContactQuadratic_continuous : Continuous (uncurry weightedContactQuadratic) := by
  unfold uncurry weightedContactQuadratic contactWeightedZeroJ contactScaledElectric
    contactEliminatedB pRaw qRaw matrixAt cross3 matrixSq matrixDot sq3 dot3
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_succ,
    Fin.sum_univ_zero,add_zero,Matrix.cons_val_zero]
  fun_prop

theorem weightedContactQuadratic_homogeneous
    (z : ContactCoeff) (s : ContactUnknown) (a : ℝ) :
    weightedContactQuadratic z (a • s) = a^2*weightedContactQuadratic z s := by
  rcases z with ⟨N,m,r,p,j,b,X⟩
  rcases s with ⟨K,c,E,B⟩
  have hP : pRaw p j (a • E) (a • B)=a • pRaw p j E B := by
    funext i
    simp only [pRaw,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hQ : contactEliminatedB m p j (a • c) (a • E) (a • B) =
      a • contactEliminatedB m p j c E B := by
    funext i
    simp only [contactEliminatedB,qRaw,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hK : matrixAt (a • K) X=a • matrixAt K X := by
    funext i
    simp only [matrixAt,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hK₂ : matrixSq (a • K)=a^2*matrixSq K := by
    simp only [matrixSq,matrixDot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hx : cross3 (a • E) (a • B)=a^2 • cross3 E B := by
    funext i
    fin_cases i <;> simp [cross3,smul_eq_mul] <;> ring
  have he (P B KX : V3) : contactScaledElectric N m b X (a • c) (a • P) (a • B)
      (a • KX)=a • contactScaledElectric N m b X c P B KX := by
    rw [contactScaledElectric,horizontalCross3_smul]
    funext i
    simp only [contactScaledElectric,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
    ring
  have hd (E B : V3) : dot3 (a • E) (a • B)=a^2*dot3 E B := by
    simp only [dot3,Pi.smul_apply,smul_eq_mul]
    ring
  simp only [weightedContactQuadratic,contactWeightedZeroJ,Prod.smul_fst,Prod.smul_snd,
    hP,hQ,hK,hK₂,hx,he,hd,sq3_smul,horizontalContact_dot_smul_right]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.contactWeightedZeroJ_read
#print axioms EMClassification.Tod4.weightedContactQuadratic_continuous
#print axioms EMClassification.Tod4.weightedContactQuadratic_homogeneous