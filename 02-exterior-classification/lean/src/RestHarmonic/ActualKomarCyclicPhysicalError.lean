import integration_tod3.RestActualOriginalPhysicalCharge

/-! The same physical corrected Komar form has the electric
mass monopole. Its imaginary spatial components, with the
very same orientation used by the two charges, have limit
minus the coefficient of g_tt. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Tod4 Tod4.LeviTable SpinClifford RestNewton
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

theorem rest_actual_Hodge_spatial_cyclic_reads_true_time_slots
    (g F : Cov2) (x : SpaceTimeModel) (hF : ∀ i j,F x i j= -F x j i) (i : Ix3) :
    restActualCyclicSpatial (hodgeTwo g F) x i=
      Real.sqrt (-(g x).det)*raiseTwo g F x 0 i.succ := by
  let R := raiseTwo g F x
  have H (i j : Ix4) : R i j= -R j i := rest_actual_raised_two_skew g F x hF i j
  fin_cases i
  · change (Real.sqrt (-(g x).det)/2)*(∑ a : Ix4,∑ b : Ix4,leviCivita 2 3 a b*R a b)=_
    norm_num [Fin.sum_univ_succ,eps_eq01,eps_eq02,eps_eq03,eps_eq12,eps_eq13,eps_eq23,
      eps2301,eps2310,H 1 0]
    ring
  · change (Real.sqrt (-(g x).det)/2)*(∑ a : Ix4,∑ b : Ix4,leviCivita 3 1 a b*R a b)=_
    norm_num [Fin.sum_univ_succ,eps_eq01,eps_eq02,eps_eq03,eps_eq12,eps_eq13,eps_eq23,
      eps3102,eps3120,H 2 0]
    ring
  · change (Real.sqrt (-(g x).det)/2)*(∑ a : Ix4,∑ b : Ix4,leviCivita 1 2 a b*R a b)=_
    norm_num [Fin.sum_univ_succ,eps_eq01,eps_eq02,eps_eq03,eps_eq12,eps_eq13,eps_eq23,
      eps1203,eps1230,H 3 0]
    ring

theorem rest_actual_flat_raise_time_slot_sign (B : Matrix Ix4 Ix4 ℝ) (i : Ix3) :
    (originalRestFlatMetric*B*originalRestFlatMetric.transpose) 0 i.succ= -B 0 i.succ := by
  unfold originalRestFlatMetric
  rw [Matrix.diagonal_transpose,Matrix.mul_diagonal,Matrix.diagonal_mul]
  fin_cases i <;> norm_num [Fin.succ]

theorem rest_actual_signed_Komar_normal_inverse_defect
    (g B : Cov2) (x : SpaceTimeModel) (σ K e P : ℝ) (hs : σ=1 ∨ σ= -1) (P0 : 0≤P)
    (hSk : ∀ i j,B x i j= -B x j i) (i : Ix3)
    (hQ : ∀ a b,|restWrittenMetricInv g x a b|≤K)
    (hD : ∀ a b,|restWrittenMetricInv g x a b-originalRestFlatMetric a b|≤e)
    (hρ : Real.sqrt (-(g x).det)≤P) :
    |σ*restActualCyclicSpatial (restWrittenSignedDual σ g B) x i+B x 0 i.succ|≤
      P*(e*(K+1)*restMaxwellAllSlotSize (B x))+
        |Real.sqrt (-(g x).det)-1| * restMaxwellAllSlotSize (B x) := by
  let ρ := Real.sqrt (-(g x).det)
  let q := raiseTwo g B x 0 i.succ
  let b := B x 0 i.succ
  have E : σ*restActualCyclicSpatial (restWrittenSignedDual σ g B) x i=restActualCyclicSpatial (hodgeTwo g B) x i := by
    have H : σ*σ=1 := by rcases hs with h | h <;> norm_num [h]
    have Q : restActualCyclicSpatial (restWrittenSignedDual σ g B) x i=σ*restActualCyclicSpatial (hodgeTwo g B) x i := by
      fin_cases i <;> rfl
    rw [Q,←mul_assoc,H,one_mul]
  rw [E,rest_actual_Hodge_spatial_cyclic_reads_true_time_slots g B x hSk i]
  change |ρ*q+b|≤_
  rw [show ρ*q+b=ρ*(q+b)+(1-ρ)*b by ring]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    have Q := rest_actual_Maxwell_raised_minus_flat_price g B x K e hQ hD 0 i.succ
    rw [rest_actual_flat_raise_time_slot_sign,sub_neg_eq_add] at Q
    exact mul_le_mul hρ Q (abs_nonneg _) P0
  · rw [abs_mul,abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (rest_actual_two_form_slot_le_all_size (B x) 0 i.succ) (abs_nonneg _)

def restActualWrittenCorrectedKomarIm (g F : Cov2) (a b : SpaceTimeModel→ℝ) (σ : ℝ) : Cov2 :=
  fun z=>Matrix.of (fun i j=>
    restWrittenSignedDual σ g (restWrittenTimeExterior g) z i j-
      2*(a z*restWrittenSignedDual σ g F z i j-b z*F z i j))

theorem rest_actual_corrected_Komar_spatial_slot_comparison
    (g F : Cov2) (a b : SpaceTimeModel→ℝ) (σ : ℝ) (z : SpaceTimeModel) (i : Ix3)
    (S A B : ℝ) (_S0 : 0≤S) (A0 : 0≤A) (sgn : σ=1 ∨ σ= -1)
    (aA : |a z|≤A) (bA : |b z|≤A)
    (Fsize : restMaxwellAllSlotSize (F z)≤B)
    (Gsize : restMaxwellAllSlotSize (restWrittenSignedDual σ g F z)≤B)
    (K : |σ*restActualCyclicSpatial (restWrittenSignedDual σ g (restWrittenTimeExterior g)) z i+
      restWrittenTimeExterior g z 0 i.succ|≤S) :
    |σ*restActualCyclicSpatial (restActualWrittenCorrectedKomarIm g F a b σ) z i+
      restWrittenTimeExterior g z 0 i.succ|≤S+4*A*B := by
  let G := restWrittenSignedDual σ g F
  let T := restWrittenSignedDual σ g (restWrittenTimeExterior g)
  let u := restActualCyclicSpatial T z i
  let f := restActualCyclicSpatial F z i
  let m := restActualCyclicSpatial G z i
  have E : restActualCyclicSpatial (restActualWrittenCorrectedKomarIm g F a b σ) z i=
      u-2*(a z*m-b z*f) := by
    fin_cases i <;> rfl
  have pf : |f|≤B := (rest_actual_cyclic_slot_le_all_size F z i).trans Fsize
  have pg : |m|≤B := (rest_actual_cyclic_slot_le_all_size G z i).trans Gsize
  have H (c v : ℝ) (hc : |c|≤A) (hv : |v|≤B) : |c*v|≤A*B := by
    rw [abs_mul]
    exact mul_le_mul hc hv (abs_nonneg _) A0
  have σ1 : |σ|=1 := by rcases sgn with h | h <;> simp [h]
  rw [E]
  rw [show σ*(u-2*(a z*m-b z*f))+restWrittenTimeExterior g z 0 i.succ=
    (σ*u+restWrittenTimeExterior g z 0 i.succ)-(σ*2)*(a z*m-b z*f) by ring]
  refine (abs_sub ..).trans (add_le_add K ?_)
  rw [abs_mul,abs_mul,σ1,abs_of_nonneg (by norm_num : (0:ℝ)≤2),one_mul]
  exact (mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add (H _ _ aA pg) (H _ _ bA pf)))
    (by norm_num)).trans_eq (by ring)

#print axioms rest_actual_Hodge_spatial_cyclic_reads_true_time_slots
#print axioms rest_actual_signed_Komar_normal_inverse_defect
#print axioms rest_actual_corrected_Komar_spatial_slot_comparison
end
end EMClassification.Tod3.RestHarmonic
