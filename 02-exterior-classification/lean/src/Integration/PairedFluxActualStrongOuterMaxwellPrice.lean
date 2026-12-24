import integration_tod3.PairedFluxActualOuterEPlusWeakLimit

/-! The true Maxwell rows give both signed E± with the original
quadratic smallness. η is any common small first-order budget
(e.g. log losses divided by radius); it is not an extra norm of
an unrelated Maxwell field. -/
namespace EMClassification.Tod3.SwitchedFlux
open Filter Function PairedGeometry
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000

theorem actual_outer_cross3_smul_left (a : ℝ) (u v : V3) :
    cross3 (a • u) v=a • cross3 u v := by
  funext i
  fin_cases i <;> simp [cross3] <;> ring

theorem actual_outer_cross3_smul_right (a : ℝ) (u v : V3) :
    cross3 u (a • v)=a • cross3 u v := by
  funext i
  fin_cases i <;> simp [cross3] <;> ring

theorem actual_outer_true_signed_E_error_same_Maxwell_price
    (S : ActualPairSlot) (E X dp db da dj : V3)
    (b η H : ℝ) (η₀ : 0≤η) (η₁ : η≤1/2) (H₀ : 1≤H)
    (np : 0<S.n)
    (rows : dp=S.n • E-cross3 X S.magnetic ∧ db=(-S.n) • S.magnetic-cross3 X E ∧
      da=S.n • S.E₁-cross3 X S.B₁ ∧ dj=(-S.n) • S.B₁-cross3 X S.E₁)
    (Xb : sq3 (S.n⁻¹ • X)≤η^2)
    (P : sq3 (S.n⁻¹ • dp)≤H^2) (B : sq3 (S.n⁻¹ • db)≤η^2)
    (A : sq3 (S.n⁻¹ • da)≤η^4) (J : sq3 (S.n⁻¹ • dj)≤η^4)
    (aB : |S.a|≤H) (jB : |S.j|≤H) (rb : |b/S.m|≤η)
    (s : ℝ) (sB : |s|≤1) :
    sq3 (EStar S E b-(s/2) • cross3 X S.c-S.n⁻¹ • dp)≤1000*H^2*η^4 := by
  let Y := S.n⁻¹ • X
  let C := S.m • S.c
  let R := S.m⁻¹ • X
  have ε : η^2≤1/4 := by
    have I := pow_le_pow_left₀ η₀ η₁ 2
    norm_num at I
    exact I
  have η2 : η^4≤η^2 := by nlinarith only [mul_nonneg (sq_nonneg η) (show 0≤1-η^2 by linarith only [ε])]
  have Hpos : 0≤H:= by linarith only [H₀]
  have H2 : 1≤H^2 := by nlinarith only [H₀,sq_nonneg (H-1)]
  have K := actual_outer_Maxwell_joint_algebra X E S.magnetic dp db S.n np rows.1 rows.2.1 (Xb.trans ε)
  have KE : sq3 E≤8*H^2 := by
    linarith only [K.1,P,B,ε,H2,norm_sq3_nonneg S.magnetic]
  have KB : sq3 S.magnetic≤18*H^2*η^2 := by
    have I := mul_le_mul Xb KE (norm_sq3_nonneg _) (sq_nonneg η)
    have Z := mul_le_mul_of_nonneg_right H2 (sq_nonneg η)
    nlinarith only [K.2,I,Z,B]
  have K₁ : sq3 S.E₁+sq3 S.B₁≤8*η^4 := by
    have I := (actual_outer_Maxwell_joint_algebra X S.E₁ S.B₁ da dj S.n np rows.2.2.1 rows.2.2.2 (Xb.trans ε)).1
    linarith only [I,A,J]
  have a₂ : S.a^2≤H^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) aB 2
  have j₂ : S.j^2≤H^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) jB 2
  have b₂ : (b/S.m)^2≤η^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) rb 2
  have s₂ : (s/2)^2≤1/4 := by
    have I := pow_le_pow_left₀ (abs_nonneg s) sB 2
    rw [sq_abs] at I
    nlinarith only [I]
  have Bcorr : C=S.magnetic+((S.a • S.B₁)-(S.j • S.E₁)) := by
    change S.m • S.c=S.magnetic+qRaw S.a S.j S.E₁ S.B₁
    rw [S.B_exact,sub_add_cancel]
  have Cb : sq3 C≤68*H^2*η^2 := by
    rw [Bcorr]
    have D := actual_outer_sq3_add_le S.magnetic ((S.a • S.B₁)-(S.j • S.E₁))
    have Q := actual_outer_sq3_sub_le (S.a • S.B₁) (S.j • S.E₁)
    rw [actual_outer_sq3_scale,actual_outer_sq3_scale] at Q
    have aS := mul_le_mul_of_nonneg_right a₂ (norm_sq3_nonneg S.B₁)
    have jS := mul_le_mul_of_nonneg_right j₂ (norm_sq3_nonneg S.E₁)
    have D₁ := mul_le_mul_of_nonneg_left K₁ (sq_nonneg H)
    have D₂ := mul_le_mul_of_nonneg_left η2 (sq_nonneg H)
    nlinarith only [D,Q,aS,jS,D₁,D₂,KB]
  have Rb : sq3 R≤η^2 := by
    have D := (inv_le_inv₀ S.m_pos np).2 S.lapse_compare
    have D' := pow_le_pow_left₀ (inv_nonneg.mpr S.m_pos.le) D 2
    rw [show sq3 R=(S.m⁻¹)^2*sq3 X from actual_outer_sq3_scale _ _]
    exact (mul_le_mul_of_nonneg_right D' (norm_sq3_nonneg _)).trans
      (by simpa only [actual_outer_sq3_scale] using Xb)
  have q₁ : sq3 (cross3 Y S.magnetic)≤18*H^2*η^4 := by
    exact (actual_outer_sq3_cross_le _ _).trans
      ((mul_le_mul Xb KB (norm_sq3_nonneg _) (sq_nonneg η)).trans_eq (by ring))
  have q₂ : sq3 ((b/S.m/2) • C)≤68*H^2*η^4 := by
    rw [actual_outer_sq3_scale]
    have G : (b/S.m/2)^2≤η^2 := by nlinarith only [b₂,sq_nonneg (b/S.m)]
    exact (mul_le_mul G Cb (norm_sq3_nonneg _) (sq_nonneg η)).trans_eq (by ring)
  have q₃ : sq3 ((s/2) • cross3 R C)≤68*H^2*η^4 := by
    rw [actual_outer_sq3_scale]
    have F : sq3 (cross3 R C)≤68*H^2*η^4 := by
      exact (actual_outer_sq3_cross_le _ _).trans
        ((mul_le_mul Rb Cb (norm_sq3_nonneg _) (sq_nonneg η)).trans_eq (by ring))
    exact (mul_le_of_le_one_left (norm_sq3_nonneg _) (s₂.trans (by norm_num))).trans F
  have id : EStar S E b-(s/2) • cross3 X S.c-S.n⁻¹ • dp=
      (cross3 Y S.magnetic-(b/S.m/2) • C)-(s/2) • cross3 R C := by
    unfold EStar Y R C
    rw [actual_outer_cross3_smul_left,actual_outer_cross3_smul_left,actual_outer_cross3_smul_right,rows.1]
    funext i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
    field_simp [np.ne',S.m_pos.ne']; ring
  rw [id]
  have D := actual_outer_sq3_sub_le (cross3 Y S.magnetic-(b/S.m/2) • C) ((s/2) • cross3 R C)
  have C' := actual_outer_sq3_sub_le (cross3 Y S.magnetic) ((b/S.m/2) • C)
  have Z := mul_nonneg (sq_nonneg H) (show 0≤η^4 by positivity)
  nlinarith only [D,C',q₁,q₂,q₃,Z]

#print axioms actual_outer_cross3_smul_left
#print axioms actual_outer_cross3_smul_right
#print axioms actual_outer_true_signed_E_error_same_Maxwell_price
end
end EMClassification.Tod3.SwitchedFlux