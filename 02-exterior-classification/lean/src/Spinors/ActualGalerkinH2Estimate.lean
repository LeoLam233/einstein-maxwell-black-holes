import integration_tod3.SpinActualFourierTrialSpace
import integration_tod3.SpinActualPeriodicHilbertEstimates

/-! Uniform smooth Galerkin H² prices for an L² scalar source.
The single lower-order coefficient price is ∂A times ∇u; no
source derivative and no assumption on the desired annihilator. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory SpinCompactness Tod4
open scoped ContDiff ENNReal BigOperators
noncomputable section

theorem le_div_of_real_energy (κ B G : ℝ) (κ₀ : 0<κ) (B₀ : 0≤B) (G₀ : 0≤G)
    (h : κ*G^2≤B*G) : G≤B/κ := by
  rcases eq_or_lt_of_le G₀ with E|P
  · rw [←E]
    exact div_nonneg B₀ κ₀.le
  · have H : (κ*G)*G≤B*G := by simpa only [pow_two,mul_assoc] using h
    exact (le_div_iff₀ κ₀).mpr (by simpa only [mul_comm G κ] using le_of_mul_le_mul_right H P)

theorem actual_Galerkin_first_gradient_bound
    (S : Finset PeriodFrequency) (S₀ : ∀ n∈S,n≠0)
    (A : Fin 3→Fin 3→CubePoint→ℝ) (hA : ∀ i j,Continuous (A i j))
    (κ : ℝ) (κ₀ : 0<κ) (ell : ∀ x v,
      κ*writtenEllipticNorm v≤writtenEllipticEnergy (fun i j=>A i j x) v)
    (f : PeriodCellScalar 1) (u : CubePoint→ℝ) (uS : u∈actualFourierTrial S)
    (eq : ∀ v∈actualFourierTrial S,
      actualPeriodBilinear 1 A u v=-(∫ x,f x*v x ∂actualCubePeriodMeasure 1)) :
    ‖actualPeriodGradient 1 u (actualFourierTrial_smooth_periodic uS).1‖≤
      (‖f‖*Real.sqrt (3/2))/κ := by
  let uC := (actualFourierTrial_smooth_periodic uS).1
  let G := ‖actualPeriodGradient 1 u uC‖
  let P := Real.sqrt (3/2)
  have A₀ := actual_periodBilinear_coercive 1 A hA κ ell u uC
  have A₁ := eq u uS
  rw [actual_periodScalar_pair 1 f u uC] at A₁
  have A₂ : -(inner ℝ f (actualPeriodScalar 1 u uC))≤‖f‖*‖actualPeriodScalar 1 u uC‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have Z := actual_periodScalar_norm_le_grad 1 one_pos u uC (actualFourierTrial_meanZero S₀ uS)
  have A₃ : ‖f‖*‖actualPeriodScalar 1 u uC‖≤‖f‖*(P*G) :=
    mul_le_mul_of_nonneg_left (by simpa only [one_pow,mul_one] using Z) (norm_nonneg _)
  apply le_div_of_real_energy κ (‖f‖*P) G κ₀ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg _)
  exact (A₀.trans (A₁ ▸ A₂)).trans (A₃.trans_eq (by ring))

theorem actual_Galerkin_second_gradient_bound
    (S : Finset PeriodFrequency)
    (A : Fin 3→Fin 3→CubePoint→ℝ) (hA : ∀ i j,ContDiff ℝ ∞ (A i j))
    (pA : ∀ i j k x,A i j (x+(1:ℝ)•cubeCoordinate k)=A i j x)
    (κ : ℝ) (κ₀ : 0<κ) (ell : ∀ x v,
      κ*writtenEllipticNorm v≤writtenEllipticEnergy (fun i j=>A i j x) v)
    (f : PeriodCellScalar 1) (u : CubePoint→ℝ) (uS : u∈actualFourierTrial S)
    (eq : ∀ v∈actualFourierTrial S,
      actualPeriodBilinear 1 A u v=-(∫ x,f x*v x ∂actualCubePeriodMeasure 1))
    (k : Fin 3) (C : ℝ) (C₀ : 0≤C)
    (hC : ∀ᵐ x ∂actualCubePeriodMeasure 1,‖periodGradMatrix (fun i j=>realAxisD k (A i j)) x‖≤C) :
    ‖actualPeriodGradient 1 (realAxisD k u)
      (smooth_chartDirectional (actualFourierTrial_smooth_periodic uS).1 _)‖≤
      (‖f‖+C*‖actualPeriodGradient 1 u (actualFourierTrial_smooth_periodic uS).1‖)/κ := by
  let uC := (actualFourierTrial_smooth_periodic uS).1
  let d := realAxisD k u
  let dC := smooth_chartDirectional uC (cubeCoordinate k)
  let H := ‖actualPeriodGradient 1 d dC‖
  let G := ‖actualPeriodGradient 1 u uC‖
  let B := fun i j=>realAxisD k (A i j)
  have dS : d∈actualFourierTrial S := actualFourierTrial_directional uS k
  have ddS : realAxisD k d∈actualFourierTrial S := actualFourierTrial_directional dS k
  have ddC := smooth_chartDirectional dC (cubeCoordinate k)
  have e := actual_periodic_second_test_identity 1 one_pos A hA pA u uC
    (actualFourierTrial_smooth_periodic uS).2 k
  have rd := eq (realAxisD k d) ddS
  rw [actual_periodScalar_pair 1 f _ ddC] at rd
  have rhs : inner ℝ f (actualPeriodScalar 1 (realAxisD k d) ddC)≤‖f‖*H :=
    ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
      (mul_le_mul_of_nonneg_left (actual_periodGradient_coordinate_le 1 d dC k) (norm_nonneg _))
  have ab : |actualPeriodBilinear 1 B u d|≤C*G*H :=
    actual_periodBilinear_abs_le 1 B (fun i j=>(smooth_chartDirectional (hA i j) _).continuous)
      C C₀ hC u d uC dC
  have lo : -(C*G*H)≤actualPeriodBilinear 1 B u d := (neg_le_neg ab).trans (neg_abs_le _)
  have aa : κ*H^2≤actualPeriodBilinear 1 A d d :=
    actual_periodBilinear_coercive 1 A (fun i j=>(hA i j).continuous) κ ell d dC
  have w : κ*H^2≤(‖f‖+C*G)*H := by
    change -actualPeriodBilinear 1 A u (realAxisD k d)=_ at e
    rw [rd,neg_neg] at e
    change inner ℝ f (actualPeriodScalar 1 (realAxisD k d) ddC)=
      actualPeriodBilinear 1 A d d+actualPeriodBilinear 1 B u d at e
    linarith only [rhs,lo,aa,e,show (‖f‖+C*G)*H=‖f‖*H+C*G*H by ring]
  exact le_div_of_real_energy κ (‖f‖+C*G) H κ₀
    (add_nonneg (norm_nonneg _) (mul_nonneg C₀ (norm_nonneg _))) (norm_nonneg _) w

#print axioms actual_Galerkin_first_gradient_bound
#print axioms actual_Galerkin_second_gradient_bound
end
end EMClassification.Tod3.SpinWeak
