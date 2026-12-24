import integration_tod3.RestActualWrittenHarmonicEinstein
import TOD2_NORM_ACTUAL_HARMONIC_DENSITIZED_INVERSE_DERIVATIVE_R2

/-! Quantitative first-derivative source on the actual original
Einstein field. All norms below are slotwise sufficient estimates;
the mixed Lorentz inverse is the original one, not a comparison
metric. The final source contains no second derivatives. -/
namespace EMClassification.Tod3.RestHarmonic
open Filter Set ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem rest_abs_sum_four (u : Ix4→ℝ) (B : ℝ) (H : ∀ i,|u i|≤B) :
    |∑ i : Ix4,u i|≤4*B := by
  have A : |∑ i : Ix4,u i|≤∑ i : Ix4,|u i| := by
    simpa only [Real.norm_eq_abs] using norm_sum_le (s:=Finset.univ) u
  refine (A.trans (Finset.sum_le_sum (fun i _=>H i))).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  rfl

theorem rest_abs_sum_four_twice
    (u : Ix4→Ix4→ℝ) (B : ℝ) (H : ∀ i j,|u i j|≤B) :
    |∑ i : Ix4,∑ j : Ix4,u i j|≤16*B := by
  exact (rest_abs_sum_four _ (4*B) (fun i=>rest_abs_sum_four (u i) B (H i))).trans_eq (by ring)

theorem rest_abs_mul_two (u v B C : ℝ) (U : |u|≤B) (V : |v|≤C) : |u*v|≤B*C := by
  rw [abs_mul]
  exact mul_le_mul U V (abs_nonneg _) ((abs_nonneg _).trans U)

theorem rest_abs_mul_three (u v w B C D : ℝ)
    (U : |u|≤B) (V : |v|≤C) (W : |w|≤D) : |u*v*w|≤B*C*D :=
  rest_abs_mul_two _ _ _ _ (rest_abs_mul_two u v B C U V) W

theorem rest_actual_first_inverse_algebra
    (g : Cov2) (x : SpaceTimeModel) (d a b : Ix4)
    (hg : ∀ a b,ContDiffAt ℝ ∞ (fun y=>g y a b) x) (hd : IsUnit (g x).det) :
    restWrittenInverseFirst g x d a b=
      -((g x)⁻¹*matrixChartPartial g x d*(g x)⁻¹) a b := by
  have GA (a b : Ix4) : DifferentiableAt ℝ (fun y=>g y a b) x :=
    (hg a b).differentiableAt (by simp)
  have QA (a b : Ix4) : DifferentiableAt ℝ (fun y=>((g y)⁻¹) a b) x :=
    (ConverseGlue.converse_actual_full_matrix_inverse_smooth g x hg hd a b).differentiableAt (by simp)
  have S := ConverseGlue.converse_actual_full_matrix_det_smooth g x hg
  have un : ∀ᶠ y in 𝓝 x,IsUnit (g y).det := by
    have E : ∀ᶠ y in 𝓝 x,(g y).det≠0 := S.continuousAt (isOpen_ne.mem_nhds (isUnit_iff_ne_zero.mp hd))
    exact E.mono (fun y e=>isUnit_iff_ne_zero.mpr e)
  exact congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M a b)
    (actual_matrixChartPartial_inv g x d GA QA un)

theorem rest_actual_inverse_derivative_same_price
    (g : Cov2) (x : SpaceTimeModel) (K d : ℝ)
    (hg : ∀ a b,ContDiffAt ℝ ∞ (fun y=>g y a b) x) (hd : IsUnit (g x).det)
    (Q : ∀ a b,|restWrittenMetricInv g x a b|≤K)
    (P : ∀ a b c,|restWrittenMetricFirst g x a b c|≤d)
    (i a b : Ix4) :
    |restWrittenInverseFirst g x i a b|≤16*K^2*d := by
  rw [rest_actual_first_inverse_algebra g x i a b hg hd,abs_neg]
  change |∑ k : Ix4, ((∑ j : Ix4,restWrittenMetricInv g x a j*restWrittenMetricFirst g x i j k)*
    restWrittenMetricInv g x k b)|≤_
  calc
    _≤4*((4*(K*d))*K) := rest_abs_sum_four _ _ (fun k=>rest_abs_mul_two _ _ _ _
      (rest_abs_sum_four _ _ (fun j=>rest_abs_mul_two _ _ _ _ (Q a j) (P i j k))) (Q k b))
    _=_ := by ring

theorem rest_actual_lower_Gamma_price
    (g : Cov2) (x : SpaceTimeModel) (d : ℝ)
    (P : ∀ a b c,|restWrittenMetricFirst g x a b c|≤d) (k i j : Ix4) :
    |restWrittenLowerGamma g x k i j|≤(3/2:ℝ)*d := by
  unfold restWrittenLowerGamma
  rw [abs_mul,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ))]
  have E := (abs_sub _ _).trans
    (add_le_add (abs_add_le (restWrittenMetricFirst g x i k j) (restWrittenMetricFirst g x j k i))
      (le_refl |restWrittenMetricFirst g x k i j|))
  have H : |restWrittenMetricFirst g x i k j|+|restWrittenMetricFirst g x j k i|+
      |restWrittenMetricFirst g x k i j|≤3*d := by linarith only [P i k j,P j k i,P k i j]
  exact (mul_le_mul_of_nonneg_left (E.trans H) (by norm_num : 0≤(1/2:ℝ))).trans_eq (by ring)

theorem rest_actual_raised_Gamma_price
    (g : Cov2) (x : SpaceTimeModel) (K d : ℝ)
    (Q : ∀ a b,|restWrittenMetricInv g x a b|≤K)
    (P : ∀ a b c,|restWrittenMetricFirst g x a b c|≤d)
    (a i j : Ix4) :
    |christoffel g x a i j|≤6*K*d := by
  rw [rest_actual_raised_Gamma]
  exact (rest_abs_sum_four _ _ (fun k=>rest_abs_mul_two _ _ _ _ (Q a k)
    (rest_actual_lower_Gamma_price g x d P k i j))).trans_eq (by ring)

theorem rest_actual_HarmonicProduct_price
    (g : Cov2) (x : SpaceTimeModel) (K d : ℝ)
    (hg : ∀ a b,ContDiffAt ℝ ∞ (fun y=>g y a b) x) (hd : IsUnit (g x).det)
    (Q : ∀ a b,|restWrittenMetricInv g x a b|≤K)
    (P : ∀ a b c,|restWrittenMetricFirst g x a b c|≤d)
    (i j : Ix4) :
    |restWrittenHarmonicProduct g x i j|≤384*K^2*d^2 := by
  unfold restWrittenHarmonicProduct restHarmonicContract
  exact (rest_abs_sum_four_twice _ _ (fun a k=>rest_abs_mul_two _ _ _ _
    (rest_actual_inverse_derivative_same_price g x K d hg hd Q P i a k)
    (rest_actual_lower_Gamma_price g x d P j a k))).trans_eq (by ring)

theorem rest_actual_Ricci_nonprincipal_price
    (g : Cov2) (x : SpaceTimeModel) (K d : ℝ)
    (hg : ∀ a b,ContDiffAt ℝ ∞ (fun y=>g y a b) x) (hd : IsUnit (g x).det)
    (Q : ∀ a b,|restWrittenMetricInv g x a b|≤K)
    (P : ∀ a b c,|restWrittenMetricFirst g x a b c|≤d)
    (i j : Ix4) :
    |restWrittenNonprincipalRicci g x i j|≤1920*K^2*d^2 := by
  unfold restWrittenNonprincipalRicci
  let A := (16*K^2*d)*((3/2:ℝ)*d)
  let B := (6*K*d)*(6*K*d)
  have e (a k b c : Ix4) (u v : Ix4) :
      |restWrittenInverseFirst g x a b k*restWrittenLowerGamma g x c u v|≤A :=
    rest_abs_mul_two _ _ _ _ (rest_actual_inverse_derivative_same_price g x K d hg hd Q P a b k)
      (rest_actual_lower_Gamma_price g x d P c u v)
  have l (a b c p q r : Ix4) :
      |christoffel g x a b c*christoffel g x p q r|≤B :=
    rest_abs_mul_two _ _ _ _ (rest_actual_raised_Gamma_price g x K d Q P a b c)
      (rest_actual_raised_Gamma_price g x K d Q P p q r)
  have E := rest_abs_sum_four_twice _ (A+A) (fun a k=>(abs_sub _ _).trans
    (add_le_add (e a k a k i j) (e j k a k i a)))
  have L := rest_abs_sum_four_twice _ (B+B) (fun a k=>(abs_sub _ _).trans
    (add_le_add (l a a k k i j) (l a j k k i a)))
  exact ((abs_add_le ..).trans (add_le_add E L)).trans_eq (by unfold A B; ring)

theorem rest_actual_Maxwell_stress_price
    (g F : Cov2) (x : SpaceTimeModel) (K e : ℝ)
    (G : ∀ a b,|g x a b|≤K)
    (Q : ∀ a b,|restWrittenMetricInv g x a b|≤K)
    (H : ∀ a b,|F x a b|≤e) (i j : Ix4) :
    |emStress g F x i j|≤(16*K+64*K^3)*e^2 := by
  have raise (a b : Ix4) : |raiseTwo g F x a b|≤16*K*K*e := by
    unfold raiseTwo
    exact (rest_abs_sum_four_twice _ _ (fun u v=>rest_abs_mul_three _ _ _ _
      _ _ (Q a u) (Q b v) (H u v))).trans_eq (by ring)
  have P := rest_abs_sum_four_twice _ (e*K*e)
    (fun a b=>rest_abs_mul_three _ _ _ _ _ _ (H i a) (Q a b) (H j b))
  have E := rest_abs_sum_four_twice _ (e*(16*K*K*e))
    (fun a b=>rest_abs_mul_two _ _ _ _ (H a b) (raise a b))
  have ii : |g x i j/4|≤K/4 := by
    rw [abs_div,abs_of_nonneg (by norm_num : 0≤(4:ℝ))]
    exact (div_le_div_iff_of_pos_right (by norm_num)).2 (G i j)
  unfold emStress
  exact ((abs_sub ..).trans (add_le_add P (rest_abs_mul_two _ _ _ _ ii E))).trans_eq (by ring)

theorem rest_actual_harmonic_Einstein_source_quadratic
    (g F : Cov2) (x : SpaceTimeModel) (K d e : ℝ)
    (hg : ∀ a b,ContDiffAt ℝ ∞ (fun y=>g y a b) x) (hd : IsUnit (g x).det)
    (G : ∀ a b,|g x a b|≤K)
    (Q : ∀ a b,|restWrittenMetricInv g x a b|≤K)
    (P : ∀ a b c,|restWrittenMetricFirst g x a b c|≤d)
    (H : ∀ a b,|F x a b|≤e) (i j : Ix4) :
    |2*restWrittenNonprincipalRicci g x i j-
      restWrittenHarmonicProduct g x i j-restWrittenHarmonicProduct g x j i-4*emStress g F x i j|≤
      4608*K^2*d^2+(64*K+256*K^3)*e^2 := by
  have R := rest_abs_mul_two (2:ℝ) _ 2 _ (by norm_num)
    (rest_actual_Ricci_nonprincipal_price g x K d hg hd Q P i j)
  have S := rest_abs_mul_two (4:ℝ) _ 4 _ (by norm_num)
    (rest_actual_Maxwell_stress_price g F x K e G Q H i j)
  have I := rest_actual_HarmonicProduct_price g x K d hg hd Q P i j
  have J := rest_actual_HarmonicProduct_price g x K d hg hd Q P j i
  exact ((abs_sub ..).trans (add_le_add ((abs_sub ..).trans
    (add_le_add ((abs_sub ..).trans (add_le_add R I)) J)) S)).trans_eq (by ring)

#print axioms rest_actual_inverse_derivative_same_price
#print axioms rest_actual_Ricci_nonprincipal_price
#print axioms rest_actual_harmonic_Einstein_source_quadratic
end
end EMClassification.Tod3.RestHarmonic
