import TOD4_HORIZONTAL_CONTACT_POSITIVE_R6

/-! Strict contact positivity in the original fields, including the
case of vanishing first potential. The trace-free K, true curvature,
and both physical Maxwell pairs all vanish at equality. -/
namespace EMClassification.Tod4
open Tod3.PairedGeometry
open scoped BigOperators
noncomputable section

theorem contactMatrixSq_zero (K : M3) (h : matrixSq K=0) : K=0 := by
  funext i j
  have hn (a b : Fin 3) : 0 ≤ K a b*K a b := mul_self_nonneg _
  have hp : K i j*K i j ≤ ∑ b : Fin 3,K i b*K i b :=
    Finset.single_le_sum (fun b _ => hn i b) (Finset.mem_univ j)
  have hi : (∑ b : Fin 3,K i b*K i b) ≤ ∑ a : Fin 3,∑ b : Fin 3,K a b*K a b :=
    Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun b _ => hn a b)) (Finset.mem_univ i)
  have hh := hp.trans hi
  unfold matrixSq matrixDot at h
  rw [h] at hh
  change K i j=0
  nlinarith only [hh]

theorem contactQuadratic_equality_zero
    (m r a b : ℝ) (K : M3) (X B U V : V3)
    (hm : 0 < m) (hr : 0 < r) (hR : r=1-a^2/2)
    (hMass : sq3 X+b^2 ≤ 2*m*r) (hSymm : ∀ i j,K i j=K j i)
    (hTr : K 0 0+K 1 1+K 2 2=0)
    (hZero : contactQuadraticActual (matrixSq K) m r a b X B (matrixAt K X) U V ≤ 0) :
    U=0 ∧ V=0 ∧ B=0 ∧ K=0 := by
  have hLow := contactQuadratic_positive_lower m r a b K X B U V hm hr hR hMass hSymm hTr
  have hA := contact_coefficient_strict (a^2) m r (sq_nonneg _) hm hr hR
  have hs : sq3 U=0 := by
    have hh := hLow.trans hZero
    have hu := norm_sq3_nonneg U
    by_contra! h
    exact (not_lt_of_ge hh) (mul_pos hA (lt_of_le_of_ne hu h.symm))
  have hU : U=0 := norm_sq3_zero U |>.mp hs
  have hZero' : (1/2)*sq3 (B+a • V)+matrixSq K+sq3 B+(1+m)*sq3 V ≤ 0 := by
    rw [hU] at hZero
    simpa [contactQuadraticActual,cross3,dot3,sq3] using hZero
  have hV := norm_sq3_nonneg V
  have hB := norm_sq3_nonneg B
  have hK := matrixSq_nonneg K
  have hFirst := norm_sq3_nonneg (B+a • V)
  have hVal : sq3 V=0 := by
    have h': (1+m)*sq3 V ≤ 0 := by linarith only [hZero',hB,hK,hFirst]
    exact le_antisymm (nonpos_of_mul_nonpos_right h' (by positivity)) hV
  have hB0 : sq3 B=0 := by rw [hVal,mul_zero,add_zero] at hZero'; linarith only [hZero',hB,hK,hFirst]
  have hK0 : matrixSq K=0 := by rw [hVal,hB0,mul_zero,add_zero,add_zero] at hZero'; linarith only [hZero',hK,hFirst]
  exact ⟨hU,(norm_sq3_zero V).mp hVal,(norm_sq3_zero B).mp hB0,contactMatrixSq_zero K hK0⟩

theorem contactActualFields_equality_zero
    (m r p j b : ℝ) (K : M3) (X E B c E1 B1 : V3)
    (hm : 0 < m) (hr : 0 < r) (hR : r=1-(p^2+j^2)/2)
    (hMass : sq3 X+b^2≤2*m*r) (hSymm : ∀ i j,K i j=K j i)
    (hTr : K 0 0+K 1 1+K 2 2=0)
    (hMC : m • c=B+qRaw p j E1 B1)
    (hE : r • E = (-(1+m)) • pRaw p j E1 B1-matrixAt K X-b • B+(m/2) • cross3 X c)
    (hZero : contactJActual m m (sq3 E1+sq3 B1) (matrixSq K) (dot3 X (cross3 E1 B1))
       c E B (pRaw p j E1 B1) ≤ 0) :
    K=0 ∧ c=0 ∧ E1=0 ∧ B1=0 ∧ B=0 ∧ E=0 := by
  let a := Real.sqrt (p^2+j^2)
  let U := (rotate p j E1 B1).1
  let V := (rotate p j E1 B1).2
  have ha : a^2=p^2+j^2 := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hRN : r = 1-a^2/2 := by rwa [ha]
  have hx : 2*r+a^2=2 := by linarith only [hRN]
  have hRot := source_rotation p j E1 B1
  have hS : sq3 U+sq3 V=sq3 E1+sq3 B1 := hRot.1
  have hP : a • U=pRaw p j E1 B1 := hRot.2.1
  have hQ : a • V=qRaw p j E1 B1 := hRot.2.2
  have hCross : cross3 U V=cross3 E1 B1 := horizontalContact_rotate_cross p j E1 B1
  have hE' : r • E = (-((1+m)*a)) • U-matrixAt K X-b • B+(m/2) • cross3 X c := by
    rw [←hP,smul_smul,neg_mul] at hE
    exact hE
  have h := horizontalContact_quadratic_at_zero (matrixSq K) m r a b X E B c (matrixAt K X) U V
    hm.ne' hr.ne' hx (by rwa [hQ]) hE'
  rw [hS,hCross,hP] at h
  have H := contactQuadratic_equality_zero m r a b K X B U V hm hr hRN hMass hSymm hTr (h ▸ hZero)
  obtain ⟨hU,hV,hB,hK⟩ := H
  have hc' : m • c = 0 := by rwa [←hQ,hV,smul_zero,hB,add_zero] at hMC
  have hc : c=0 := (smul_eq_zero.mp hc').resolve_left hm.ne'
  have hSe : sq3 E1+sq3 B1=0 := by
    rw [←hS,hU,hV]
    simp [sq3,dot3]
  have hhE : E1=0 :=
    (norm_sq3_zero E1).mp (by linarith only [hSe,norm_sq3_nonneg E1,norm_sq3_nonneg B1])
  have hhB : B1=0 :=
    (norm_sq3_zero B1).mp (by linarith only [hSe,norm_sq3_nonneg E1,norm_sq3_nonneg B1])
  have hE0 : r • E=0 := by
    rw [hU,hK,hB,hc] at hE'
    have hKX : matrixAt (0 : M3) X = 0 := by
      funext i
      simp [matrixAt]
    have hCross0 : cross3 X 0 = 0 := by
      funext i
      fin_cases i <;> simp [cross3]
    rw [hKX,hCross0,smul_zero,smul_zero,smul_zero,sub_zero,sub_zero,add_zero] at hE'
    exact hE'
  exact ⟨hK,hc,hhE,hhB,hB,(smul_eq_zero.mp hE0).resolve_left hr.ne'⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.contactQuadratic_equality_zero
#print axioms EMClassification.Tod4.contactActualFields_equality_zero