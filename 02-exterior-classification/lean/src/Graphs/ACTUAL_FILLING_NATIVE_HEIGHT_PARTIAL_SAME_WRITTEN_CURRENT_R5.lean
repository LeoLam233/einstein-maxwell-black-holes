import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_TRUE_HEIGHT_RAY_DIVERGENCE_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HEIGHT_RAY_POINTWISE_PHYSICAL_SYMBOL_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HEIGHT_RAY_COEFFICIENT_DIFFERENTIABLE_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HOLDER_LOCAL_SAME_POLYNOMIAL_RESIDUAL
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_C2_CURRENT_WRITTEN_LAPLACE
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_GRAPH_SLOPE_SAME_C2_HEIGHT_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_REGISTERED_C2_RESIDUAL_R5
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The actual directional derivative of the nonlinear compact
graph equation is the physical divergence used by its inverse,
with the same induced metric and positive weight. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Matrix Metric MeasureTheory
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinWeak EMClassification.Tod3.ChartCovariance
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section
variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]

set_option maxHeartbeats 2400000 in
theorem actualFilling_native_height_derivative_equals_same_weighted_linear_current
    (A H : ActualSpatialMetricAtlas B) (HC : ∀ p,H.chart p=A.chart p)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (TC : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (w V : B→ℝ) (W : ContMDiff CutModel 𝓘(ℝ) ∞ w) (VC : ContMDiff CutModel 𝓘(ℝ) 2 V)
    (S : ActualFillingC2RegisteredGraphData A)
    (read : ∀ p y,y∈(A.chart p).target→(actualAxisRepack (S.read p y)).2=y)
    (sameH : ∀ p y,y∈(A.chart p).target→H.metric p y=
      actualFillingAdaptedSpatialMetric (actualFillingGraphShearedMetric (S.G p (S.read p y))
        (WithLp.toLp 2 (S.slope p (S.read p y)))))
    (sameW : ∀ p y,y∈(A.chart p).target→w ((A.chart p).symm y)=
      Real.sqrt (H.metric p y).det/Real.sqrt (A.metric p y).det*
        (stationaryGraphPressure (S.G p) (S.slope p) (S.read p y))⁻¹)
    (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) :
    let C := actualFillingNativeC2LinearCurrent A H HC he TC w V W VC
    let v := actualFillingNativeGraphSlope A V p
    HasDerivAt (fun t=>
      (∑ i : Ix3,chartDirectional (endUnitAxis i) (fun x=>
        stationaryGraphSpatialFlux (S.G p) (actualFillingSameWrittenSlopeRay (S.slope p) v t) (S.read p x) i) y)/
        actualHorizontalChartDensity (A.metric p) y) (C.writtenDiv p y) 0 := by
  intro C v
  let g := fun x=>S.G p (S.read p x)
  let O := (A.chart p).target
  have U := (A.chart p).open_target.mem_nhds Y
  have Q (a b : Ix4) : DifferentiableAt ℝ (fun x=>(g x)⁻¹ a b) y :=
    ((actualMatrix_inverse_coefficient_contDiffOn O g (S.metricSmooth p)
      (fun x X=>(S.negative p x X).ne) a b).contDiffAt U).differentiableAt (by simp)
  have R : DifferentiableAt ℝ (fun x=>Real.sqrt (-(g x).det)) y :=
    ((((actualMatrix_det_contDiffOn O g (S.metricSmooth p)).neg).sqrt
      (fun x X=>(neg_pos.mpr (S.negative p x X)).ne')).contDiffAt U).differentiableAt (by simp)
  have hs (i : Ix3) : DifferentiableAt ℝ (fun x=>S.slope p (S.read p x) i) y :=
    ((S.slopeC1 p i).contDiffAt U).differentiableAt (by simp)
  have H₂ (b : B) := actualFilling_written_scalar_C2_on_same_chart (A.chart b) (he b) V VC
  have vs (i : Ix3) : DifferentiableAt ℝ (fun x=>v (S.read p x) i) y := by
    have h := actualFilling_native_graph_slope_C1_from_same_C2_height A V S.read read H₂ p i
    exact (h.contDiffAt U).differentiableAt (by simp)
  have D := actualFilling_physical_pressure_and_numerator_differentiable_on_same_chart 1
    (S.G p) (S.slope p) (S.read p) y Q R hs (X':=SpaceModel) (fun _=>0)
  have D' := actualFilling_true_height_ray_coefficients_differentiable (S.G p) (S.slope p) v (S.read p) y Q R hs vs
  have T : ∀ᶠ x in 𝓝 y,(g x).det<0 ∧ ((g x)⁻¹).transpose=(g x)⁻¹ ∧
      0<stationaryGraphPressure (S.G p) (S.slope p) (S.read p x) :=
    ((A.chart p).open_target.eventually_mem Y).mono (fun x X=>
      ⟨S.negative p x X,S.inverseSymmetric p x X,S.pressure p x X⟩)
  let L := fun (i : Ix3) x=>∑ j : Ix3,actualFillingNativeWrittenPrincipal A H w p x i j*v (S.read p x) j
  have E : ∀ᶠ x in 𝓝 y,∀ i,HasDerivAt
    (fun t=>stationaryGraphSpatialFlux (S.G p) (actualFillingSameWrittenSlopeRay (S.slope p) v t) (S.read p x) i)
    (L i x) 0 := by
    filter_upwards [(A.chart p).open_target.eventually_mem Y] with x X i
    exact actualFilling_true_height_ray_point_symbol_is_same_native_divergence_coefficient A H w p x
      (S.G p) (S.slope p) v (S.read p) X (S.negative p x X) (S.inverseSymmetric p x X) (S.pressure p x X) i
      (sameH p x X) (H.metricPositive p x (by rwa [HC p])) (sameW p x X)
  have h := actualFilling_directional_derivative_of_true_written_stationary_graph_divergence
    (S.G p) (S.slope p) v (S.read p) y (actualHorizontalChartDensity (A.metric p) y) L
    D.2 D'.1 D.1 D'.2.1 D'.2.2 T E
  have c (i : Ix3) : L i=ᶠ[𝓝 y] (fun x=>∑ j : Ix3,
        actualFillingNativeWrittenPrincipal A H w p x i j*chartDirectional (endUnitAxis j) (V∘(A.chart p).symm) x) := by
    filter_upwards [(A.chart p).open_target.eventually_mem Y] with x X
    unfold L
    apply Finset.sum_congr rfl
    intro j _
    change _*chartDirectional (endUnitAxis j) (V∘(A.chart p).symm) (actualAxisRepack (S.read p x)).2=_
    rw [read p x X]
  have c' (i : Ix3) := congrArg (fun Z : SpaceModel→L[ℝ]ℝ=>Z (endUnitAxis i)) (c i).fderiv_eq
  have ld := actualFilling_native_C2_linear_current_div_reads_written_principal A H HC he TC w V W VC p y Y
  change C.writtenDiv p y=_ at ld
  rw [ld]
  convert h using 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have dd (j : Ix3) : DifferentiableAt ℝ
      (fun x=>actualFillingNativeWrittenPrincipal A H w p x i j*
        chartDirectional (endUnitAxis j) (V∘(A.chart p).symm) x) y := by
    have k := actualFilling_native_written_principal_same_density_smooth A H HC w W p (he p) i j
    have vC : ContDiffOn ℝ 1 (chartDirectional (endUnitAxis j) (V∘(A.chart p).symm)) O :=
      ((H₂ p).fderiv_of_isOpen (A.chart p).open_target (m:=1) (by norm_num)).clm_apply contDiffOn_const
    exact (((k.of_le (show (1:WithTop ENat)≤∞ from WithTop.coe_le_coe.mpr (le_top : (1:ENat)≤⊤))).mul vC).contDiffAt U).differentiableAt (by decide)
  let f (j : Ix3) (x : SpaceModel) := actualFillingNativeWrittenPrincipal A H w p x i j*
      chartDirectional (endUnitAxis j) (V∘(A.chart p).symm) x
  have P : chartDirectional (endUnitAxis i) (fun x=>∑ j : Ix3,f j x) y =
      ∑ j : Ix3,chartDirectional (endUnitAxis i) (f j) y := by
    unfold chartDirectional
    rw [fderiv_fun_sum (u:=(Finset.univ : Finset Ix3)) (fun j _=>dd j),_root_.sum_apply]
  have P' : chartDirectional (endUnitAxis i) (L i) y =
      chartDirectional (endUnitAxis i) (fun x=>∑ j : Ix3,f j x) y := c' i
  exact P.symm.trans P'.symm

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_height_derivative_equals_same_weighted_linear_current
