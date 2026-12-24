import C30RSeatSpin.OriginalPhysicalTheLiteralFilledReflectionKeepsBothMeasuredClockPressuresAndTheirActualComparisonAngleR2
import C30RTod5TheFixedActualComparisonHeightReadsTheSameTemporalPressureInEveryPhysicalChartR2

/-! For the relative limit parameter there need not yet be a whole
maximal graph. An actual reflected stationary metric nevertheless
reads the same centered pressure of the fixed, even late reference
height on both genuine copies. No auxiliary admissible graph at
that parameter is used in this conormal calculation. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.SpinClifford Tod3.ChartCovariance Tod3.SwitchedFlux Tod3.StationaryTransform
open scoped Topology Manifold ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [T2Space B] [IsManifold CutModel ∞ B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B] [CompactSpace B] [PreconnectedSpace B]

theorem c30rTod2_the_same_even_late_height_has_identical_centered_pressure_under_the_actual_stationary_copy_exchange_at_any_parameter
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (s : ℝ) (ρ : B→B) (S : C30RTod5TrueStationarySpatialAction A D s ρ)
    (w : B→ℝ)
    (wc : ∀ p,ContDiffOn ℝ 2 (w∘(A.chart p).symm) (A.chart p).target)
    (even : ∀ x,w (ρ x)=w x) (x : B) :
    actualFillingCenteredNativePressure A D s x (w∘(A.chart x).symm)=
      actualFillingCenteredNativePressure A D s (ρ x) (w∘(A.chart (ρ x)).symm) := by
  let y := A.chart x x
  have Y : y∈(A.chart x).target := (A.chart x).map_source (A.memSource x)
  obtain ⟨q,O,Oo,yO,_OT,fc,fr,metric⟩ := S.2 x y Y
  let F := (A.chart q)∘ρ∘(A.chart x).symm
  let z := F y
  let J := actualSpatialJacobian F y
  let C := actualFillingStationaryBlock J
  let K := actualFillingStationaryBlock J⁻¹
  let G := D.metricAt s q (actualFillingNativeADMRead q z)
  let H := D.metricAt s x (actualFillingNativeADMRead x y)
  let a := actualFillingTimeGraphConormal (actualFillingNativeGraphSlope A w x (actualFillingNativeADMRead x y))
  let b := actualFillingTimeGraphConormal (actualFillingNativeGraphSlope A w q (actualFillingNativeADMRead q z))
  have Z : z∈(A.chart q).target := (fr y yO).1
  have zr : (A.chart q).symm z=ρ x :=
    (fr y yO).2.1.trans (congrArg ρ ((A.chart x).left_inv (A.memSource x)))
  have ju : IsUnit J.det := isUnit_iff_ne_zero.mpr (fr y yO).2.2
  have gu : IsUnit G.det := isUnit_iff_ne_zero.mpr
    (actualFilling_native_ADM_metric_same_negative_and_symmetric D s q z Z).1.ne
  have ck : C*K=1 := by
    change actualFillingStationaryBlock J*actualFillingStationaryBlock J⁻¹=1
    rw [actualFilling_stationary_block_product,Matrix.mul_nonsing_inv _ ju,actualFilling_stationary_block_one]
  have met : H=C.transpose*G*C := metric y yO
  have inv : H⁻¹=K*G⁻¹*K.transpose := by
    rw [met]
    exact actualFilling_stationary_written_inverse_pull J G ju gu
  have FD : DifferentiableAt ℝ F y := (fc.contDiffAt (Oo.mem_nhds yO)).differentiableAt (by norm_num)
  have WD : DifferentiableAt ℝ (w∘(A.chart q).symm) z :=
    ((wc q).contDiffAt ((A.chart q).open_target.mem_nhds Z)).differentiableAt (by norm_num)
  have funRead : (w∘(A.chart x).symm)=ᶠ[𝓝 y] ((w∘(A.chart q).symm)∘F) := by
    filter_upwards [Oo.eventually_mem yO] with v V
    change w ((A.chart x).symm v)=w ((A.chart q).symm (F v))
    rw [(fr v V).2.1,even]
  have slope :
      actualFillingNativeGraphSlope A w x (actualFillingNativeADMRead x y)=
        J.transpose.mulVec (actualFillingNativeGraphSlope A w q (actualFillingNativeADMRead q z)) := by
    funext i
    simp only [actualFillingNativeGraphSlope,actualFillingNativeADMRead,
      ContinuousLinearEquiv.apply_symm_apply,Matrix.mulVec,dotProduct,Matrix.transpose_apply]
    change fderiv ℝ (w∘(A.chart x).symm) y (endUnitAxis i)=
      ∑ j : Ix3,actualSpatialJacobian F y j i*fderiv ℝ (w∘(A.chart q).symm) z (endUnitAxis j)
    rw [funRead.fderiv_eq]
    exact actual_spatial_chart_directional_chain F (w∘(A.chart q).symm) y FD WD i
  have cov : a=C.transpose.mulVec b := by
    unfold a b
    rw [slope]
    exact (actualFilling_stationary_block_conormal_pull_same J
      (actualFillingNativeGraphSlope A w q (actualFillingNativeADMRead q z))).symm
  have pₓ : actualFillingCenteredNativePressure A D s x (w∘(A.chart x).symm)=
      -(a ⬝ᵥ (H⁻¹*ᵥ a)) :=
    actualFilling_true_pressure_same_full_conormal_quadratic (D.metricAt s x)
      (actualFillingNativeGraphSlope A w x) (actualFillingNativeADMRead x y)
      (actualFilling_native_ADM_metric_same_negative_and_symmetric D s x y Y).2
  let p := actualFillingNativeADMRead q z
  let θ := c30rTod5TrueComparisonClock (w∘(A.chart q).symm) 0
  have readSpace : (actualAxisRepack p).2=z := by
    simp only [p,actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
  have readCov : graphActualClockCovector θ p=b := by
    have E := c30rTod5_true_comparison_clock_has_the_conormal_of_its_own_fixed_height
      (w∘(A.chart q).symm) 0 p (readSpace.symm ▸ WD)
    change graphActualClockCovector θ p=_
    rw [E]
    rfl
  have circle : graphActualClockSquare (D.metricAt s q) θ p= -(b ⬝ᵥ (G⁻¹*ᵥ b)) := by
    unfold graphActualClockSquare graphActualClockGradient
    rw [readCov]
    rfl
  have centered := c30rTod5_the_fixed_comparison_clocks_actual_pressure_is_the_same_centered_native_pressure_at_every_height_and_every_chart
    A D s w wc q z Z 0 0
  change graphActualClockSquare (D.metricAt s q) θ p=
    actualFillingCenteredNativePressure A D s ((A.chart q).symm z) (w∘(A.chart ((A.chart q).symm z)).symm) at centered
  rw [zr] at centered
  rw [pₓ,cov,inv,←centered,circle]
  exact (actualFilling_stationary_norm_pressure_transport C K G⁻¹ b ck).2

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_same_even_late_height_has_identical_centered_pressure_under_the_actual_stationary_copy_exchange_at_any_parameter

