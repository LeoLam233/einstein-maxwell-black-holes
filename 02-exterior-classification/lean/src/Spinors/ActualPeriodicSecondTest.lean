import integration_tod3.SpinActualPeriodicMatrixHilbert
import integration_tod3.SpinActualPeriodicSmoothOperators
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Genuine second-coordinate periodic test. Its commutator is
first derivative of the actual matrix times the original gradient;
there is neither a derivative charge on the L² source nor a seam. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory SpinCompactness
open scoped ContDiff ENNReal BigOperators
noncomputable section

abbrev realAxisD (i : Fin 3) := chartDirectional (cubeCoordinate i)

theorem realAxisD_mixed (u : CubePoint→ℝ) (hu : ContDiff ℝ ∞ u)
    (i j : Fin 3) (x : CubePoint) : realAxisD i (realAxisD j u) x=realAxisD j (realAxisD i u) x := by
  let H := fderiv ℝ (fderiv ℝ u) x
  have hm : ContDiffAt ℝ 2 u x := (hu.of_le (by simp)).contDiffAt
  have C := (hm.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero
  have E (s t : Fin 3) : realAxisD s (realAxisD t u) x=H (cubeCoordinate s) (cubeCoordinate t) := by
    let K : (CubePoint→L[ℝ] ℝ)→L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (cubeCoordinate t)
    have D := K.hasFDerivAt.comp x C.hasFDerivAt
    change HasFDerivAt (fun y=>K (fderiv ℝ u y)) _ x at D
    change fderiv ℝ (fun y=>K (fderiv ℝ u y)) x (cubeCoordinate s)=_
    rw [D.fderiv]
    rfl
  rw [E,E]
  exact (hm.isSymmSndFDerivAt (by simp)) _ _

def actualPeriodBilinear (T : ℝ) (A : Fin 3→Fin 3→CubePoint→ℝ) (p q : CubePoint→ℝ) : ℝ :=
  ∫ x,inner ℝ (periodGradMatrix A x (writtenCubeGradient p x)) (writtenCubeGradient q x)
    ∂actualCubePeriodMeasure T

theorem actualPeriodBilinear_read (T : ℝ) (A : Fin 3→Fin 3→CubePoint→ℝ)
    (p q : CubePoint→ℝ) :
    actualPeriodBilinear T A p q=
      ∫ x,∑ i,∑ j,A i j x*realAxisD j p x*realAxisD i q x ∂actualCubePeriodMeasure T := by
  unfold actualPeriodBilinear
  apply integral_congr_ae
  exact ae_of_all _ (fun x=>by
    change inner ℝ (periodGradMatrix A x (writtenCubeGradient p x)) (writtenCubeGradient q x)=
      ∑ i,∑ j,A i j x*realAxisD j p x*realAxisD i q x
    rw [periodGradMatrix_pair]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [writtenCubeGradient_apply,writtenCubeGradient_apply]
    ring)

theorem actualPeriodBilinear_finite_read (T : ℝ) (A : Fin 3→Fin 3→CubePoint→ℝ)
    (hA : ∀ i j,Continuous (A i j)) (p q : CubePoint→ℝ)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) :
    actualPeriodBilinear T A p q=
      ∑ i,∑ j,(∫ x,A i j x*realAxisD j p x*realAxisD i q x ∂actualCubePeriodMeasure T) := by
  rw [actualPeriodBilinear_read,integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    exact integral_finsetSum _ (fun j _=>continuous_actual_periodCell_integrable T _
      (((hA i j).mul (smooth_chartDirectional hp _).continuous).mul (smooth_chartDirectional hq _).continuous))
  · intro i _
    exact integrable_finsetSum _ (fun j _=>continuous_actual_periodCell_integrable T _
      (((hA i j).mul (smooth_chartDirectional hp _).continuous).mul (smooth_chartDirectional hq _).continuous))

theorem actual_periodic_second_test_identity
    (T : ℝ) (hT : 0<T) (A : Fin 3→Fin 3→CubePoint→ℝ)
    (hA : ∀ i j,ContDiff ℝ ∞ (A i j))
    (perA : ∀ i j k x,A i j (x+T•cubeCoordinate k)=A i j x)
    (u : CubePoint→ℝ) (hu : ContDiff ℝ ∞ u)
    (perU : ∀ i : Fin 3,∀ x,u (x+T•cubeCoordinate i)=u x) (k : Fin 3) :
    -actualPeriodBilinear T A u (realAxisD k (realAxisD k u)) =
      actualPeriodBilinear T A (realAxisD k u) (realAxisD k u) +
      actualPeriodBilinear T (fun i j=>realAxisD k (A i j)) u (realAxisD k u) := by
  let μ := actualCubePeriodMeasure T
  let d := realAxisD k u
  have hd : ContDiff ℝ ∞ d := smooth_chartDirectional hu _
  have dd : ContDiff ℝ ∞ (realAxisD k d) := smooth_chartDirectional hd _
  have bd : ∀ i : Fin 3,∀ x,d (x+T•cubeCoordinate i)=d x :=
    actual_periodic_axis_directional T u hu perU k
  have flux (i j : Fin 3) := actual_periodic_mul_flux T A hA perA u hu perU i j
  have E (i j : Fin 3) :
      -(∫ x,A i j x*realAxisD j u x*realAxisD i (realAxisD k d) x ∂μ) =
        (∫ x,A i j x*realAxisD j d x*realAxisD i d x ∂μ) +
        (∫ x,realAxisD k (A i j) x*realAxisD j u x*realAxisD i d x ∂μ) := by
    let P := fun x=>A i j x*realAxisD j u x
    let Q := realAxisD i d
    have H := actual_periodCell_axis_byParts T hT P Q (flux i j).1
      (smooth_chartDirectional hd _) (flux i j).2 (actual_periodic_axis_directional T d hd bd i) k
    have r₁ : (∫ x,P x*realAxisD k Q x ∂μ)=
        (∫ x,A i j x*realAxisD j u x*realAxisD i (realAxisD k d) x ∂μ) :=
      integral_congr_ae (ae_of_all μ (fun x=>
        congrArg (P x*·) (realAxisD_mixed d hd k i x)))
    have r₂ : (∫ x,realAxisD k P x*Q x ∂μ)=
        (∫ x,A i j x*realAxisD j d x*realAxisD i d x ∂μ) +
        (∫ x,realAxisD k (A i j) x*realAxisD j u x*realAxisD i d x ∂μ) := by
      let p := fun x=>A i j x*realAxisD j d x*realAxisD i d x
      let q := fun x=>realAxisD k (A i j) x*realAxisD j u x*realAxisD i d x
      have pI : Integrable p μ := continuous_actual_periodCell_integrable T _
        (((hA i j).continuous.mul (smooth_chartDirectional hd _).continuous).mul (smooth_chartDirectional hd _).continuous)
      have qI : Integrable q μ := continuous_actual_periodCell_integrable T _
        (((smooth_chartDirectional (hA i j) _).continuous.mul (smooth_chartDirectional hu _).continuous).mul
          (smooth_chartDirectional hd _).continuous)
      refine (integral_congr_ae (ae_of_all μ (fun x=>?_))).trans (integral_add pI qI)
      change chartDirectional (cubeCoordinate k) (fun y=>A i j y*realAxisD j u y) x*Q x=p x+q x
      rw [writtenCubeDirectional_mul (A i j) (realAxisD j u) (hA i j) (smooth_chartDirectional hu _) k x]
      have C := realAxisD_mixed u hu k j x
      change realAxisD k (realAxisD j u) x=realAxisD j d x at C
      change (realAxisD k (A i j) x*realAxisD j u x+A i j x*realAxisD k (realAxisD j u) x)*Q x=_
      rw [C]
      dsimp [p,q,Q]
      ring
    change (∫ x,realAxisD k P x*Q x ∂μ)=-(∫ x,P x*realAxisD k Q x ∂μ) at H
    rw [r₁,r₂] at H
    exact H.symm
  rw [actualPeriodBilinear_finite_read T A (fun i j=>(hA i j).continuous) u (realAxisD k d) hu dd,
    actualPeriodBilinear_finite_read T A (fun i j=>(hA i j).continuous) d d hd hd,
    actualPeriodBilinear_finite_read T (fun i j=>realAxisD k (A i j))
      (fun i j=>(smooth_chartDirectional (hA i j) _).continuous) u d hu hd]
  have R : (∑ i,∑ j,-(∫ x,A i j x*realAxisD j u x*realAxisD i (realAxisD k d) x ∂μ)) =
      ∑ i,∑ j,((∫ x,A i j x*realAxisD j d x*realAxisD i d x ∂μ) +
        (∫ x,realAxisD k (A i j) x*realAxisD j u x*realAxisD i d x ∂μ)) :=
    Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>E i j))
  simpa only [Finset.sum_neg_distrib,Finset.sum_add_distrib] using R

#print axioms realAxisD_mixed
#print axioms actual_periodic_second_test_identity
end
end EMClassification.Tod3.SpinWeak
