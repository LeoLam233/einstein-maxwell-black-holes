import TOD4_HORIZONTAL_CONTACT_POLYNOMIAL_R4

/-! The actual derivative loss in the contact inequality. Its
right hand side is the physical squared length in the same
oriented horizontal frame, not a new source or differentiability
assumption. -/
namespace EMClassification.Tod4
open Set Filter Function Tod3.PairedGeometry
noncomputable section

theorem contactOriented_slot_le_sqrt (u : V3) (i : Fin 3) : |u i|≤Real.sqrt (sq3 u) := by
  rw [←Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  fin_cases i
  · change (u 0)^2≤u 0*u 0+u 1*u 1+u 2*u 2
    nlinarith only [sq_nonneg (u 1),sq_nonneg (u 2)]
  · change (u 1)^2≤u 0*u 0+u 1*u 1+u 2*u 2
    nlinarith only [sq_nonneg (u 0),sq_nonneg (u 2)]
  · change (u 2)^2≤u 0*u 0+u 1*u 1+u 2*u 2
    nlinarith only [sq_nonneg (u 0),sq_nonneg (u 1)]

theorem contactUnknown_charge_dot_bound
    (p j : ℝ) (K : M3) (c E₁ B₁ dq : V3) :
    |dot3 dq (pRaw p j E₁ B₁)| ≤
      (3*(|p|+|j|)) * ‖((K,c,E₁,B₁) : ContactUnknown)‖ * Real.sqrt (sq3 dq) := by
  let S : ContactUnknown := (K,c,E₁,B₁)
  have he : ‖E₁‖≤‖S‖ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hb : ‖B₁‖≤‖S‖ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hPi (V : V3) (i : Fin 3) : |V i|≤‖V‖ := by
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg V)).mp le_rfl i
  have hP (i : Fin 3) : |pRaw p j E₁ B₁ i|≤(|p|+|j|)*‖S‖ := by
    change |p*E₁ i+j*B₁ i|≤_
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left ((hPi E₁ i).trans he) (abs_nonneg p))
      (mul_le_mul_of_nonneg_left ((hPi B₁ i).trans hb) (abs_nonneg j))
  have hProd (i : Fin 3) : |dq i*pRaw p j E₁ B₁ i|≤
      Real.sqrt (sq3 dq)*((|p|+|j|)*‖S‖) := by
    rw [abs_mul]
    exact mul_le_mul (contactOriented_slot_le_sqrt dq i) (hP i)
      (abs_nonneg _) (Real.sqrt_nonneg _)
  let D := fun i : Fin 3=>dq i*pRaw p j E₁ B₁ i
  change |D 0+D 1+D 2|≤_
  calc
    _ ≤ |D 0+D 1|+|D 2| := abs_add_le _ _
    _ ≤ |D 0|+|D 1|+|D 2| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (3*(|p|+|j|))*‖S‖*Real.sqrt (sq3 dq) := by
      change |dq 0*pRaw p j E₁ B₁ 0|+|dq 1*pRaw p j E₁ B₁ 1|+|dq 2*pRaw p j E₁ B₁ 2|≤_
      linarith only [hProd 0,hProd 1,hProd 2]

theorem horizontalContact_divergence_quadratic_error
    (N m r p j b κ divFlux : ℝ) (X c E B E₁ B₁ dq : V3) (K : M3)
    (hN : 0<N) (hr : 0<r) (hκ : 0<κ)
    (hB : m • c=B+qRaw p j E₁ B₁)
    (hE : (2*N)⁻¹ • dq =
        r • E+(1+m) • pRaw p j E₁ B₁+matrixAt K X+b • B+(N/2-m^2/N) • cross3 X c)
    (hPositive : κ*‖((K,c,E₁,B₁) : ContactUnknown)‖^2 ≤ contactWeightedZeroJ N m r p j b X K c E₁ B₁)
    (hFlux : divFlux = -N*contactJActual N m (sq3 E₁+sq3 B₁) (matrixSq K)
      (dot3 X (cross3 E₁ B₁)) c E B (pRaw p j E₁ B₁)) :
    divFlux ≤ ((3*(|p|+|j|))^2/(4*κ*r))*sq3 dq := by
  let S : ContactUnknown := (K,c,E₁,B₁)
  let J := contactJActual N m (sq3 E₁+sq3 B₁) (matrixSq K)
    (dot3 X (cross3 E₁ B₁)) c E B (pRaw p j E₁ B₁)
  let B₀ := 3*(|p|+|j|)
  have hh := horizontalContact_exact_dq_price N m r p j b X c E B E₁ B₁ dq K hN.ne' hr.ne' hB hE
  change J=contactZeroJ N m r p j b X K c E₁ B₁-(N*r)⁻¹*dot3 dq (pRaw p j E₁ B₁) at hh
  have hR : N*r*J=contactWeightedZeroJ N m r p j b X K c E₁ B₁-dot3 dq (pRaw p j E₁ B₁) := by
    rw [hh,mul_sub,contactWeightedZeroJ_read _ _ _ _ _ _ _ _ _ _ _ hN.ne' hr.ne',←mul_assoc,
      mul_inv_cancel₀ (mul_ne_zero hN.ne' hr.ne'),one_mul]
  have hDot : dot3 dq (pRaw p j E₁ B₁)≤ B₀*‖S‖*Real.sqrt (sq3 dq) :=
    (le_abs_self _).trans (contactUnknown_charge_dot_bound p j K c E₁ B₁ dq)
  have hPos : κ*‖S‖^2-B₀*‖S‖*Real.sqrt (sq3 dq)≤N*r*J := by
    rw [hR]
    exact sub_le_sub hPositive hDot
  have hY := contactYoung_negative_remainder (N*r*J) κ B₀ ‖S‖ (Real.sqrt (sq3 dq)) hκ hPos
  rw [Real.sq_sqrt (norm_sq3_nonneg _)] at hY
  have hI : divFlux*r≤ (B₀^2/(4*κ))*sq3 dq := by
    rw [show divFlux= -N*J from hFlux]
    linarith only [hY]
  have hEq : ((3*(|p|+|j|))^2/(4*κ*r))*sq3 dq = ((B₀^2/(4*κ))*sq3 dq)/r := by
    dsimp only [B₀]
    field_simp
  rw [hEq]
  exact (le_div_iff₀ hr).mpr hI

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.contactOriented_slot_le_sqrt
#print axioms EMClassification.Tod4.contactUnknown_charge_dot_bound
#print axioms EMClassification.Tod4.horizontalContact_divergence_quadratic_error