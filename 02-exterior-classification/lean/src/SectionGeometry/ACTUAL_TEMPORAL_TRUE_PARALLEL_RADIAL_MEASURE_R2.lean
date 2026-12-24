import TOD4_S1_ACTUAL_TEMPORAL_EXP_KERNEL_TRUE_CHANGE_OF_VARIABLES_R5
import TOD4_ACTUAL_DUAL_CHART_R6

open Set Filter Function MeasureTheory Matrix
open scoped Topology BigOperators ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- A radial tangent density combines the same pointwise
auxiliary metric with its real positive volume density.
The absolute determinant also permits this definition off of
the region on which the chosen written metric is positive. -/
def actualS1MetricRadialDensity (g : Cov2) (ψ : ℝ→ℝ)
    (z : GeodesicState) : ℝ :=
  Real.sqrt |(g z.1).det| * ψ (chartB g z.1 z.2 z.2)

theorem actualS1_native_gram_det_for_transport
    (g : Cov2) (x z : SpaceTimeModel) (L : SpaceTimeModel→L[ℝ]SpaceTimeModel)
    (pair : ∀ v w,chartB g z (L v) (L w)=chartB g x v w) :
    (g x).det=L.det^2*(g z).det := by
  let J := fluxTransferMatrix L
  have Eq : g x=J.transpose*g z*J := by
    ext i j
    rw [fluxTransferMatrix_pair,←chartB_axes g x i j]
    exact (pair (eAxis i) (eAxis j)).symm
  rw [Eq,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  change (fluxTransferMatrix L).det*(g z).det*(fluxTransferMatrix L).det=_
  rw [fluxTransferMatrix_det]
  ring

theorem actualS1_metric_radial_density_covariant_under_original_transport
    (g : Cov2) (x z : SpaceTimeModel) (L : SpaceTimeModel→L[ℝ]SpaceTimeModel)
    (pair : ∀ v w,chartB g z (L v) (L w)=chartB g x v w) (ψ : ℝ→ℝ) (v : SpaceTimeModel) :
    |L.det| * actualS1MetricRadialDensity g ψ (z,L v)=actualS1MetricRadialDensity g ψ (x,v) := by
  simp only [actualS1MetricRadialDensity,pair]
  have A : |L.det^2*(g z).det|=L.det^2*|(g z).det| := by
    rw [abs_mul,show |L.det^2|=L.det^2 from abs_of_nonneg (sq_nonneg L.det)]
  rw [actualS1_native_gram_det_for_transport g x z L pair,A,
    Real.sqrt_mul (sq_nonneg L.det),Real.sqrt_sq_eq_abs,mul_assoc]

/-- Genuine same Haar integral of the original point-dependent
radial density, moved by a linear auxiliary isometry. In
particular the moving displaced-path average can be taken with
one fixed domain measure at time zero. -/
theorem actualS1_metric_radial_integral_preserved_by_original_parallel
    (g : Cov2) (x z : SpaceTimeModel) (P : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (pair : ∀ v w,chartB g z (P v) (P w)=chartB g x v w) (ψ : ℝ→ℝ)
    (h : SpaceTimeModel→ℝ) :
    (∫ v,actualS1MetricRadialDensity g ψ (z,v)*h v)=
      ∫ v,actualS1MetricRadialDensity g ψ (x,v)*h (P v) := by
  let F := fun v=>actualS1MetricRadialDensity g ψ (z,v)*h v
  let L := P.toContinuousLinearMap
  have E : L '' (univ : Set SpaceTimeModel)=univ :=
    image_univ.trans P.surjective.range_eq
  have T := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure SpaceTimeModel)
    MeasurableSet.univ (fun x _=>L.hasFDerivAt.hasFDerivWithinAt) P.injective.injOn F
  simp only [E,Measure.restrict_univ] at T
  rw [show (fun v=>actualS1MetricRadialDensity g ψ (z,v)*h v)=F from rfl,T]
  apply integral_congr_ae
  filter_upwards with v
  change |L.det| • (actualS1MetricRadialDensity g ψ (z,L v)*h (L v))=
    actualS1MetricRadialDensity g ψ (x,v)*h (L v)
  rw [smul_eq_mul,←mul_assoc,actualS1_metric_radial_density_covariant_under_original_transport g x z L pair]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_native_gram_det_for_transport
#print axioms EMClassification.Tod4.actualS1_metric_radial_density_covariant_under_original_transport
#print axioms EMClassification.Tod4.actualS1_metric_radial_integral_preserved_by_original_parallel