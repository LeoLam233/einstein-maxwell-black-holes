import TOD2_NORM_KILLING_COMM_R4
import TOD4_REAL_GRAPH_CONORMAL
import NULL_AREA_ACTUAL_WEIGHTED_DIVERGENCE_R3

/-! C30R §6.3: the actual four-dimensional divergence of the future
normal of a stationary graph is the spatial weighted flux. The time
component is eliminated by the actual stationary germ, not dropped
from a corotating chart. -/
namespace EMClassification.Tod4
open Filter Set Function
open scoped BigOperators Topology
noncomputable section

abbrev GraphSlopeField := SpaceTimeModel → Ix3 → ℝ

def stationaryGraphPressure (G : Cov2) (p : GraphSlopeField) (x : SpaceTimeModel) : ℝ :=
  let q := (G x)⁻¹
  0 - q 0 0 + 2*(∑ i : Ix3, q 0 i.succ * p x i) -
    (∑ i : Ix3, ∑ j : Ix3, q i.succ j.succ * p x i * p x j)

def stationaryGraphNormalCoord (G : Cov2) (p : GraphSlopeField) (x : SpaceTimeModel) :
    SpaceTimeModel :=
  WithLp.toLp 2 fun a =>
    ((∑ j : Ix3, ((G x)⁻¹) a j.succ * p x j) - ((G x)⁻¹) a 0) /
      Real.sqrt (stationaryGraphPressure G p x)

def stationaryGraphSpatialFlux (G : Cov2) (p : GraphSlopeField)
    (x : SpaceTimeModel) (i : Ix3) : ℝ :=
  chartVolumeDensity G x * stationaryGraphNormalCoord G p x i.succ

theorem stationaryGraphFlux_original_formula (G : Cov2) (p : GraphSlopeField)
    (x : SpaceTimeModel) (i : Ix3) (hneg : (G x).det < 0) :
    stationaryGraphSpatialFlux G p x i =
      Real.sqrt (-(G x).det) *
        ((∑ j : Ix3, ((G x)⁻¹) i.succ j.succ * p x j) - ((G x)⁻¹) i.succ 0) /
          Real.sqrt (stationaryGraphPressure G p x) := by
  change Real.sqrt |(G x).det| * (_ / _) = _
  rw [abs_of_neg hneg, mul_div_assoc]

theorem stationaryGraphNormalCoord_differentiable
    (G : Cov2) (p : GraphSlopeField) (x : SpaceTimeModel)
    (hInv : MetricJetAt (fun y => (G y)⁻¹) x)
    (hp : ∀ i, DifferentiableAt ℝ (fun y => p y i) x)
    (hP : 0 < stationaryGraphPressure G p x) (a : Ix4) :
    DifferentiableAt ℝ (fun y => stationaryGraphNormalCoord G p y a) x := by
  have hS (a : Ix4) : DifferentiableAt ℝ (fun y =>
      ∑ j : Ix3, ((G y)⁻¹) a j.succ * p y j) x := by
    apply DifferentiableAt.fun_sum
    intro j _
    exact (hInv a j.succ).mul (hp j)
  have hQ : DifferentiableAt ℝ (fun y =>
      ∑ i : Ix3, ∑ j : Ix3, ((G y)⁻¹) i.succ j.succ * p y i * p y j) x := by
    apply DifferentiableAt.fun_sum
    intro i _
    apply DifferentiableAt.fun_sum
    intro j _
    exact ((hInv i.succ j.succ).mul (hp i)).mul (hp j)
  have hF : DifferentiableAt ℝ (fun y => (0 : ℝ) - ((G y)⁻¹) 0 0) x :=
    (differentiableAt_const (c:=(0:ℝ))).sub (hInv 0 0)
  have hPr : DifferentiableAt ℝ (stationaryGraphPressure G p) x :=
    (hF.add ((hS 0).const_mul 2)).sub hQ
  let N : SpaceTimeModel → ℝ := fun y => (∑ j : Ix3, ((G y)⁻¹) a j.succ * p y j) - ((G y)⁻¹) a 0
  let D : SpaceTimeModel → ℝ := fun y => Real.sqrt (stationaryGraphPressure G p y)
  have hN : DifferentiableAt ℝ N x := (hS a).sub (hInv a 0)
  have hD : DifferentiableAt ℝ D x := hPr.sqrt hP.ne'
  have h0 : D x ≠ 0 := Real.sqrt_ne_zero'.mpr hP
  have hInv' : DifferentiableAt ℝ (fun v : ℝ => v⁻¹) (D x) :=
    differentiableAt_inv h0
  have hDiv : DifferentiableAt ℝ (fun y : SpaceTimeModel => N y * (D y)⁻¹) x :=
    hN.mul (hInv'.comp x hD)
  simpa only [stationaryGraphNormalCoord,div_eq_mul_inv,N,D] using hDiv
theorem stationaryGraphTimeFlux_partial_zero (G : Cov2) (p : GraphSlopeField) (x : SpaceTimeModel)
    (hG : MetricJetAt G x) (hneg : (G x).det < 0)
    (hInv : MetricJetAt (fun y => (G y)⁻¹) x)
    (hp : ∀ i, DifferentiableAt ℝ (fun y => p y i) x)
    (hP : 0 < stationaryGraphPressure G p x)
    (hTime : ∀ᶠ t : ℝ in 𝓝 0, G (normChartLine x (eAxis 0) t) = G x ∧
      p (normChartLine x (eAxis 0) t) = p x) :
    chartPartial (fun y => chartVolumeDensity G y * stationaryGraphNormalCoord G p y 0) x 0 = 0 := by
  let f : SpaceTimeModel → ℝ := fun y => chartVolumeDensity G y * stationaryGraphNormalCoord G p y 0
  have he : f ∘ normChartLine x (eAxis 0) =ᶠ[𝓝 (0:ℝ)] fun _ => f x := by
    filter_upwards [hTime] with t ht
    dsimp only [Function.comp_apply,f,chartVolumeDensity,stationaryGraphNormalCoord,stationaryGraphPressure]
    rw [ht.1,ht.2]
  have hD : DifferentiableAt ℝ f x :=
    (chartVolume_differentiable G x hG hneg).mul (stationaryGraphNormalCoord_differentiable G p x hInv hp hP 0)
  exact (norm_chart_line_differentiates f (eAxis 0) hD).unique
    ((hasDerivAt_const (0:ℝ) (f x)).congr_of_eventuallyEq he)

theorem stationaryGraphMeanCurvature_reads_actual_spatialDiv
    (G : Cov2) (p : GraphSlopeField) (x : SpaceTimeModel)
    (hG : MetricJetAt G x) (hsym : (G x).transpose = G x) (hneg : (G x).det < 0)
    (hInv : MetricJetAt (fun y => (G y)⁻¹) x)
    (hp : ∀ i, DifferentiableAt ℝ (fun y => p y i) x)
    (hP : 0 < stationaryGraphPressure G p x)
    (hTime : ∀ᶠ t : ℝ in 𝓝 0, G (normChartLine x (eAxis 0) t) = G x ∧
      p (normChartLine x (eAxis 0) t) = p x) :
    chartVectorDivergence G (stationaryGraphNormalCoord G p) x =
      (∑ i : Ix3, chartPartial (fun y => stationaryGraphSpatialFlux G p y i) x i.succ) /
        chartVolumeDensity G x := by
  have hWeight := chartVolume_weighted_actual G (stationaryGraphNormalCoord G p) x hG hsym hneg
    (stationaryGraphNormalCoord_differentiable G p x hInv hp hP)
  have h0 : chartVolumeDensity G x ≠ 0 := by
    unfold chartVolumeDensity
    exact Real.sqrt_ne_zero'.mpr (abs_pos.mpr hneg.ne)
  unfold chartWeightedDivergence at hWeight
  rw [Fin.sum_univ_succ, stationaryGraphTimeFlux_partial_zero G p x hG hneg hInv hp hP hTime,
    zero_add] at hWeight
  apply (eq_div_iff h0).mpr
  rw [mul_comm]
  exact hWeight.symm

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.stationaryGraphFlux_original_formula
#print axioms EMClassification.Tod4.stationaryGraphTimeFlux_partial_zero
#print axioms EMClassification.Tod4.stationaryGraphMeanCurvature_reads_actual_spatialDiv