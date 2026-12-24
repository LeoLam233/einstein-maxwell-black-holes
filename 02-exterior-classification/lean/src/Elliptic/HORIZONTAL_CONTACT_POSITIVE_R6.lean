import TOD4_HORIZONTAL_CONTACT_AT_ZERO_R4

/-! Completion of the three controlled squares in C30R (contactquad).
The 2/3 coefficient comes from the trace-free Hessian in the same
spatial frame, the magnetic coefficient keeps exact cross orthogonality. -/
namespace EMClassification.Tod4
open Tod3.PairedGeometry
open scoped BigOperators
noncomputable section

theorem contactVector_completion (C s : ℝ) (hC : 0 < C) (V W : V3) :
    -(s^2/C)*sq3 W ≤ C*sq3 V+2*s*dot3 V W := by
  let d := s/C
  have h := mul_nonneg hC.le (norm_sq3_nonneg (V+d • W))
  have hx : C*sq3 (V+d • W) =
      C*sq3 V+2*s*dot3 V W+(s^2/C)*sq3 W := by
    unfold d
    simp [sq3,dot3,smul_eq_mul]
    field_simp
    ring
  rw [hx] at h
  linarith only [h]

theorem contactMatrix_completion (s : ℝ) (K : M3) (X U : V3)
    (hSymm : ∀ i j, K i j=K j i) (hTr : K 0 0+K 1 1+K 2 2=0) :
    -(s^2*(2/3)*sq3 X*sq3 U) ≤ matrixSq K+2*s*dot3 (matrixAt K X) U := by
  let A := tracefreeDyad X U
  have hp := matrixSq_nonneg (K+s • A)
  have hS : matrixSq (K+s • A) = matrixSq K+2*s*matrixDot K A+s^2*matrixSq A := by
    simp [matrixSq,matrixDot,Fin.sum_univ_succ,smul_eq_mul]
    ring
  have hy : matrixSq A ≤ (2/3)*sq3 X*sq3 U := by
    unfold A
    rw [tracefreeDyad_sq]
    have hb := norm_sq3_nonneg (cross3 X U)
    rw [cross3_Lagrange] at hb
    linarith only [hb]
  rw [hS,exact_symmetric_tracefree_pairing K X U hSymm hTr] at hp
  have hy' := mul_le_mul_of_nonneg_left hy (sq_nonneg s)
  nlinarith only [hp,hy']

theorem contactQuadratic_positive_lower
    (m r a b : ℝ) (K : M3) (X B U V : V3)
    (hm : 0 < m) (hr : 0 < r) (_hR : r=1-a^2/2)
    (hMass : sq3 X+b^2 ≤ 2*m*r)
    (hSymm : ∀ i j, K i j=K j i) (hTr : K 0 0+K 1 1+K 2 2=0) :
    (1+m-a^2+2*a^2/r-2*m/(r*(1+m)))*sq3 U ≤
      contactQuadraticActual (matrixSq K) m r a b X B (matrixAt K X) U V := by
  let W := cross3 X U
  let s := sq3 U
  let xx := sq3 X
  have hs : 0 ≤ s := norm_sq3_nonneg U
  have hx : 0 ≤ xx := norm_sq3_nonneg X
  have hW : sq3 W ≤ xx*s := by
    rw [show sq3 W = xx*s-(dot3 X U)^2 from cross3_Lagrange X U]
    linarith only [sq_nonneg (dot3 X U)]
  have hOrth : dot3 U W=0 := dot3_self_cross X U
  have hBnorm : sq3 ((2*b) • U+W)=4*b^2*s+sq3 W := by
    have h : sq3 ((2*b) • U+W) =
        4*b^2*s+sq3 W+4*b*dot3 U W := by
      simp [sq3,dot3,s,smul_eq_mul]
      ring
    simpa only [hOrth,mul_zero,add_zero] using h
  have hK := contactMatrix_completion (a/r) K X U hSymm hTr
  have hB := contactVector_completion 1 (a/(2*r)) (by norm_num) B ((2*b) • U+W)
  have hV := contactVector_completion (1+m) (1/r) (by positivity) V W
  have hBigSquare := mul_nonneg (show 0 ≤ (1/2:ℝ) by norm_num) (norm_sq3_nonneg (B+a • V))
  have h₀ : (a^2/r^2)*(2/3*xx*s) +
      (a^2/(4*r^2))*(4*b^2*s+sq3 W)+ (1/(r^2*(1+m)))*sq3 W ≤
      (2*m/r)*(a^2+1/(1+m))*s := by
    have hV0 := mul_le_mul_of_nonneg_left hW (show 0 ≤ a^2/(4*r^2)+1/(r^2*(1+m)) by positivity)
    have hMass0 : ((2/3+1/4):ℝ)*xx+b^2 ≤ 2*m*r := by
      nlinarith only [hx,hMass]
    have hx0 : xx ≤ 2*m*r := by nlinarith only [hMass,sq_nonneg b]
    have hAll := add_le_add
      (mul_le_mul_of_nonneg_left hMass0 (show 0 ≤ (a^2/r^2)*s by positivity))
      (mul_le_mul_of_nonneg_left hx0 (show 0 ≤ (1/(r^2*(1+m)))*s by positivity))
    have hT : (a^2/r^2)*(2/3*xx*s)+(a^2/(4*r^2))*(4*b^2*s+sq3 W)+
      (1/(r^2*(1+m)))*sq3 W ≤
      (a^2/r^2)*s*((2/3+1/4)*xx+b^2)+(1/(r^2*(1+m)))*s*xx := by
      linear_combination hV0
    refine hT.trans (hAll.trans_eq ?_)
    field_simp
  have hCoeff : (1+m-a^2+(2*(1+m)*a^2/r))-(2*m/r)*(a^2+1/(1+m)) =
    1+m-a^2+2*a^2/r-2*m/(r*(1+m)) := by
    field_simp
    ring
  have hku : 2*(a/r)=2*a/r := by ring
  have hb0 : 2*(a/(2*r))=a/r := by ring
  have hv0 : 2*(1/r)=2/r := by ring
  have hb1 : (a/(2*r))^2/1=a^2/(4*r^2) := by ring
  have hv1 : (1/r)^2/(1+m)=1/(r^2*(1+m)) := by
    have hr0 : r ≠ 0 := hr.ne'
    have hm0 : 1+m ≠ 0 := by positivity
    field_simp
  have hk1 : (a/r)^2=a^2/r^2 := by ring
  rw [hku,hk1] at hK
  rw [hb0,hb1,hBnorm,one_mul] at hB
  rw [hv0,hv1] at hV
  rw [←hCoeff]
  change _ ≤ (1/2)*sq3 (B+a • V)+matrixSq K+(2*a/r)*dot3 (matrixAt K X) U+
    sq3 B+(a/r)*dot3 B ((2*b) • U+W)+(1+m)*sq3 V+(2/r)*dot3 V W+
    (1+m-a^2+2*(1+m)*a^2/r)*s
  linear_combination hK+hB+hV+hBigSquare+h₀

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.contactVector_completion
#print axioms EMClassification.Tod4.contactMatrix_completion
#print axioms EMClassification.Tod4.contactQuadratic_positive_lower