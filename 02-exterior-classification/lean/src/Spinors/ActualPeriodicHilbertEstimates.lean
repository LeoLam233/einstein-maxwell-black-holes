import integration_tod3.SpinActualPeriodicSourceSolve
import integration_tod3.SpinActualPeriodicSecondTest

/-! True periodic Hilbert prices used in the Galerkin H² estimate.
All L² norms are on the selected product Lebesgue cell. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory SpinCompactness Tod4
open scoped ContDiff ENNReal BigOperators
noncomputable section

theorem actual_periodScalar_pair (T : ℝ) (f : PeriodCellScalar T)
    (p : CubePoint→ℝ) (hp : ContDiff ℝ ∞ p) :
    (∫ x,f x*p x ∂actualCubePeriodMeasure T)=inner ℝ f (actualPeriodScalar T p hp) := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (actualCell_continuous_memLp T p hp.continuous)] with x hx
  change f x*p x=inner ℝ (f x) ((actualCell_continuous_memLp T p hp.continuous).toLp p x)
  rw [hx,Real.inner_apply,mul_comm]

theorem actual_periodGradient_coordinate_le (T : ℝ) (p : CubePoint→ℝ)
    (hp : ContDiff ℝ ∞ p) (i : Fin 3) :
    ‖actualPeriodScalar T (realAxisD i p) (smooth_chartDirectional hp _)‖≤
      ‖actualPeriodGradient T p hp‖ := by
  unfold actualPeriodScalar actualPeriodGradient
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [actual_Lp_norm_sq_integral,actual_Lp_norm_sq_integral]
  have c₁ : Continuous (fun x=>‖realAxisD i p x‖^2) :=
    (smooth_chartDirectional hp _).continuous.norm.pow 2
  have c₂ : Continuous (fun x=>‖writtenCubeGradient p x‖^2) :=
    (writtenCubeGradient_continuous p hp).norm.pow 2
  apply integral_mono (continuous_actual_periodCell_integrable T _ c₁)
    (continuous_actual_periodCell_integrable T _ c₂)
  intro x
  change ‖realAxisD i p x‖^2≤‖writtenCubeGradient p x‖^2
  rw [Real.norm_eq_abs,sq_abs,EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (f:=fun j : Fin 3=>(writtenCubeGradient p x j)^2)
    (fun j _=>sq_nonneg (writtenCubeGradient p x j)) (Finset.mem_univ i)

theorem actual_periodMatrixCLM_apply_bound
    (T : ℝ) (A : CubePoint→CubeGrad→L[ℝ] CubeGrad)
    (hA : AEStronglyMeasurable A (actualCubePeriodMeasure T))
    (C : ℝ) (C₀ : 0≤C) (hC : ∀ᵐ x ∂actualCubePeriodMeasure T,‖A x‖≤C)
    (f : PeriodCellGradient T) :
    ‖stationaryGraphL2Coefficient (actualCubePeriodMeasure T) A hA C C₀ hC f‖≤C*‖f‖ := by
  let μ := actualCubePeriodMeasure T
  let l := stationaryGraphL2Coefficient μ A hA C C₀ hC f
  have H : ∀ᵐ x ∂μ,‖l x‖≤C*‖f x‖ := by
    filter_upwards [stationaryGraphL2Coefficient_ae_read μ A hA C C₀ hC f,hC] with x h h₀
    rw [h]
    exact ((A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right h₀ (norm_nonneg _))
  have E := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable l) H 2
  change ‖l‖≤C*‖f‖
  rw [Lp.norm_def,Lp.norm_def]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) E).trans_eq
    (by rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal C₀])

theorem actual_periodBilinear_L2_inner
    (T : ℝ) (A : Fin 3→Fin 3→CubePoint→ℝ) (hA : ∀ i j,Continuous (A i j))
    (C : ℝ) (C₀ : 0≤C) (hC : ∀ᵐ x ∂actualCubePeriodMeasure T,‖periodGradMatrix A x‖≤C)
    (p q : CubePoint→ℝ) (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) :
    actualPeriodBilinear T A p q=
      inner ℝ (stationaryGraphL2Coefficient (actualCubePeriodMeasure T) (periodGradMatrix A)
        (periodGradMatrix_continuous A hA).aestronglyMeasurable C C₀ hC (actualPeriodGradient T p hp))
        (actualPeriodGradient T q hq) := by
  rw [MeasureTheory.L2.inner_def]
  unfold actualPeriodBilinear
  apply integral_congr_ae
  filter_upwards [stationaryGraphL2Coefficient_ae_read (actualCubePeriodMeasure T) (periodGradMatrix A)
      (periodGradMatrix_continuous A hA).aestronglyMeasurable C C₀ hC (actualPeriodGradient T p hp),
    MemLp.coeFn_toLp (actualCell_continuous_memLp T _ (writtenCubeGradient_continuous p hp)),
    MemLp.coeFn_toLp (actualCell_continuous_memLp T _ (writtenCubeGradient_continuous q hq))] with x a b c
  rw [a]
  change inner ℝ (periodGradMatrix A x (writtenCubeGradient p x)) (writtenCubeGradient q x)=
    inner ℝ (periodGradMatrix A x ((actualPeriodGradient T p hp) x)) ((actualPeriodGradient T q hq) x)
  rw [show (actualPeriodGradient T p hp) x=writtenCubeGradient p x from b,
    show (actualPeriodGradient T q hq) x=writtenCubeGradient q x from c]

theorem actual_periodBilinear_abs_le
    (T : ℝ) (A : Fin 3→Fin 3→CubePoint→ℝ) (hA : ∀ i j,Continuous (A i j))
    (C : ℝ) (C₀ : 0≤C) (hC : ∀ᵐ x ∂actualCubePeriodMeasure T,‖periodGradMatrix A x‖≤C)
    (p q : CubePoint→ℝ) (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) :
    |actualPeriodBilinear T A p q|≤C*‖actualPeriodGradient T p hp‖*‖actualPeriodGradient T q hq‖ := by
  rw [actual_periodBilinear_L2_inner T A hA C C₀ hC p q hp hq]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (actual_periodMatrixCLM_apply_bound T _ _ C C₀ hC _) (norm_nonneg _))

theorem actual_periodBilinear_coercive
    (T : ℝ) (A : Fin 3→Fin 3→CubePoint→ℝ) (hA : ∀ i j,Continuous (A i j))
    (κ : ℝ) (ell : ∀ x v,κ*writtenEllipticNorm v≤writtenEllipticEnergy (fun i j=>A i j x) v)
    (p : CubePoint→ℝ) (hp : ContDiff ℝ ∞ p) :
    κ*‖actualPeriodGradient T p hp‖^2≤actualPeriodBilinear T A p p := by
  obtain ⟨C,C₀,hC⟩ := periodGradMatrix_bound T A hA
  rw [actual_periodBilinear_L2_inner T A hA C C₀ hC p p hp hp]
  exact stationaryGraphL2Coefficient_elliptic (actualCubePeriodMeasure T) _ _ C κ C₀ hC
    (ae_of_all _ (fun x v=>periodGradMatrix_energy A x κ (ell x) v)) _

theorem actual_periodScalar_norm_le_grad (T : ℝ) (hT : 0<T) (p : CubePoint→ℝ)
    (hp : ContDiff ℝ ∞ p) (zp : (∫ x,p x ∂actualCubePeriodMeasure T)=0) :
    ‖actualPeriodScalar T p hp‖≤Real.sqrt ((3/2)*T^2)*‖actualPeriodGradient T p hp‖ := by
  have z : 0≤(3/2)*T^2 := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt z]
  exact actual_periodCell_meanZero_Poincare_norm T hT p hp zp

#print axioms actual_periodGradient_coordinate_le
#print axioms actual_periodMatrixCLM_apply_bound
#print axioms actual_periodBilinear_abs_le
#print axioms actual_periodBilinear_coercive
end
end EMClassification.Tod3.SpinWeak
