import TOD4_HORIZONTAL_CONTACT_POSITIVE_KERNEL_R4

/-! C30R's non-rotated contact quadratic in one genuine oriented
horizontal frame. Eliminating E and B makes the dependence on the
original p,j smooth at p=j=0. The precise dq bill, not a remainder
assumption, is the term −(N r)⁻¹⟨dq,P⟩. -/
namespace EMClassification.Tod4
open Tod3.PairedGeometry
noncomputable section

def contactEliminatedB (m p j : ℝ) (c E₁ B₁ : V3) : V3 :=
  m • c-qRaw p j E₁ B₁

def contactErhs (N m b : ℝ) (X c P B KX : V3) : V3 :=
  (-(1+m)) • P-KX-b • B+(m^2/N-N/2) • cross3 X c

def contactZeroE (N m r b : ℝ) (X c P B KX : V3) : V3 :=
  r⁻¹ • contactErhs N m b X c P B KX

def contactZeroJ (N m r p j b : ℝ) (X : V3) (K : M3) (c E₁ B₁ : V3) : ℝ :=
  let P := pRaw p j E₁ B₁
  let B := contactEliminatedB m p j c E₁ B₁
  let E := contactZeroE N m r b X c P B (matrixAt K X)
  contactJActual N m (sq3 E₁+sq3 B₁) (matrixSq K) (dot3 X (cross3 E₁ B₁)) c E B P

theorem contactZeroE_read (N m r b : ℝ) (X c P B KX : V3) (hr : r≠0) :
    r • contactZeroE N m r b X c P B KX = contactErhs N m b X c P B KX := by
  rw [contactZeroE,smul_smul,mul_inv_cancel₀ hr,one_smul]

theorem horizontalContact_exact_dq_price
    (N m r p j b : ℝ) (X c E B E₁ B₁ dq : V3) (K : M3)
    (hN : N≠0) (hr : r≠0)
    (hB : m • c=B+qRaw p j E₁ B₁)
    (hE : (2*N)⁻¹ • dq =
      r • E+(1+m) • pRaw p j E₁ B₁+matrixAt K X+b • B+(N/2-m^2/N) • cross3 X c) :
    contactJActual N m (sq3 E₁+sq3 B₁) (matrixSq K) (dot3 X (cross3 E₁ B₁))
        c E B (pRaw p j E₁ B₁) =
      contactZeroJ N m r p j b X K c E₁ B₁ -
        (N*r)⁻¹*dot3 dq (pRaw p j E₁ B₁) := by
  let P := pRaw p j E₁ B₁
  let E₀ := contactZeroE N m r b X c P B (matrixAt K X)
  have hb : contactEliminatedB m p j c E₁ B₁=B := by
    rw [contactEliminatedB,hB,add_sub_cancel_right]
  have he₀ := contactZeroE_read N m r b X c P B (matrixAt K X) hr
  have hDiff : E=E₀+((2*N*r)⁻¹) • dq := by
    funext i
    apply (mul_left_cancel₀ hr)
    have a := congrFun hE i
    have z := congrFun he₀ i
    change (r • E₀) i = _ at z
    simp only [contactErhs,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul] at a z ⊢
    change r*E i=r*(E₀ i+(2*N*r)⁻¹*dq i)
    change r*E₀ i=-(1+m)*P i-(matrixAt K X) i-b*B i+(m^2/N-N/2)*cross3 X c i at z
    have hCoef : r*(2*N*r)⁻¹=(2*N)⁻¹ := by field_simp
    change (2*N)⁻¹*dq i=r*E i+(1+m)*P i+(matrixAt K X) i+b*B i+
      (N/2-m^2/N)*cross3 X c i at a
    rw [mul_add,←mul_assoc,hCoef]
    linear_combination a.symm-z
  unfold contactZeroJ
  simp only [hb]
  change contactJActual N m _ _ _ c E B P=contactJActual N m _ _ _ c E₀ B P-_
  rw [hDiff]
  unfold contactJActual
  have hf : 2*(2*N*r)⁻¹=(N*r)⁻¹ := by field_simp
  simp only [dot3,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination
    -(dq 0*P 0+dq 1*P 1+dq 2*P 2)*hf

theorem horizontalContact_zero_quadratic_positive
    (m r p j b : ℝ) (X : V3) (K : M3) (c E₁ B₁ : V3)
    (hm : 0<m) (hr : 0<r) (hR : r=1-(p^2+j^2)/2)
    (hMass : sq3 X+b^2≤2*m*r) (hSymm : ∀ i j,K i j=K j i)
    (hTr : K 0 0+K 1 1+K 2 2=0)
    (hNotZero : ¬ (K=0 ∧ c=0 ∧ E₁=0 ∧ B₁=0)) :
    0<contactZeroJ m m r p j b X K c E₁ B₁ := by
  by_contra! h
  let B := contactEliminatedB m p j c E₁ B₁
  let E := contactZeroE m m r b X c (pRaw p j E₁ B₁) B (matrixAt K X)
  have hB : m • c=B+qRaw p j E₁ B₁ := by
    dsimp only [B,contactEliminatedB]
    rw [sub_add_cancel]
  have hE : r • E= (-(1+m)) • pRaw p j E₁ B₁-matrixAt K X-b • B+(m/2) • cross3 X c := by
    apply (contactZeroE_read m m r b X c (pRaw p j E₁ B₁) B (matrixAt K X) hr.ne').trans
    have hCoef : m^2/m-m/2=m/2 := by field_simp; ring
    simp only [contactErhs,hCoef]
  have h0 := contactActualFields_equality_zero m r p j b K X E B c E₁ B₁ hm hr hR hMass
    hSymm hTr hB hE h
  exact hNotZero ⟨h0.1,h0.2.1,h0.2.2.1,h0.2.2.2.1⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.contactZeroE_read
#print axioms EMClassification.Tod4.horizontalContact_exact_dq_price
#print axioms EMClassification.Tod4.horizontalContact_zero_quadratic_positive