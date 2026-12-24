import TOD4_GRAPH_ACTUAL_FILLING_STATIONARY_REGISTERED_CURRENT
import TOD4_HORIZONTAL_CONTACT_ACTUAL_PHYSICAL_WEAK_PRODUCER_R3
import TOD4_GRAPH_APPENDIX_ACTUAL_ITERATED_AFFINE_ROWS_R4

/-! The actual nonlinear graph residual at a C² graph has a
genuinely C¹ fixed-density current on its stationary orbit
base. It therefore has exact physical mean zero, before
Banach-space linearization and without smoothing the graph. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Matrix
open EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
variable {B : Type*} [TopologicalSpace B]

set_option maxHeartbeats 1500000 in
theorem actualFilling_registered_nonlinear_current_is_true_C1
    (A : ActualSpatialMetricAtlas B)
    (G : B→Cov2) (r : B→SpaceModel→SpaceTimeModel) (p : B→GraphSlopeField)
    (metricC : ∀ q i j,ContDiffOn ℝ ∞ (fun y=>G q (r q y) i j) (A.chart q).target)
    (slopeC : ∀ q i,ContDiffOn ℝ 1 (fun y=>p q (r q y) i) (A.chart q).target)
    (neg : ∀ q y,y∈(A.chart q).target→(G q (r q y)).det<0)
    (P : ∀ q y,y∈(A.chart q).target→0<stationaryGraphPressure (G q) (p q) (r q y)) :
    ∀ q i,ContDiffOn ℝ 1 (fun y=>actualFillingRegisteredGraphCurrent A G r p q y i)
        (A.chart q).target := by
  intro b i
  let O := (A.chart b).target
  let h := fun y=>G b (r b y)
  let Q := fun y=>(h y)⁻¹
  let v := fun j y=>p b (r b y) j
  let P₀ := fun y=>stationaryGraphPressure (G b) (p b) (r b y)
  let B := fun y=>(∑ j : Ix3,Q y i.succ j.succ*v j y)-Q y i.succ 0
  have sumC (f : Ix3→SpaceModel→ℝ) (F : ∀ j,ContDiffOn ℝ 1 (f j) O) :
      ContDiffOn ℝ 1 (fun y=>∑ j : Ix3,f j y) O := by
    simpa only [Fin.sum_univ_three] using ((F 0).add (F 1)).add (F 2)
  have QC (j k : Ix4) : ContDiffOn ℝ 1 (fun y=>Q y j k) O :=
    (actualMatrix_inverse_coefficient_contDiffOn O h (metricC b)
      (fun y hy=>(neg b y hy).ne) j k).of_le (by simp)
  have Pc : ContDiffOn ℝ 1 P₀ O := by
    change ContDiffOn ℝ 1 (fun y=>0-Q y 0 0+2*(∑ j : Ix3,Q y 0 j.succ*v j y)-
      (∑ j : Ix3,∑ k : Ix3,Q y j.succ k.succ*v j y*v k y)) O
    have A : ContDiffOn ℝ 1 (fun y=>∑ j : Ix3,Q y 0 j.succ*v j y) O :=
      sumC (fun j y=>Q y 0 j.succ*v j y) (fun j=>(QC 0 j.succ).mul (slopeC b j))
    have B : ContDiffOn ℝ 1 (fun y=>∑ j : Ix3,∑ k : Ix3,Q y j.succ k.succ*v j y*v k y) O :=
      sumC (fun j y=>∑ k : Ix3,Q y j.succ k.succ*v j y*v k y)
        (fun j=>sumC (fun k y=>Q y j.succ k.succ*v j y*v k y)
          (fun k=>((QC j.succ k.succ).mul (slopeC b j)).mul (slopeC b k)))
    exact ((contDiffOn_const.sub (QC 0 0)).add (contDiffOn_const.mul A)).sub B
  have BC : ContDiffOn ℝ 1 B O :=
    (sumC (fun j y=>Q y i.succ j.succ*v j y)
      (fun j=>(QC i.succ j.succ).mul (slopeC b j))).sub (QC i.succ 0)
  have dC : ContDiffOn ℝ 1 (fun y=>Real.sqrt (-(h y).det)) O :=
    (((actualMatrix_det_contDiffOn O h (metricC b)).neg).sqrt
      (fun y hy=>(neg_pos.mpr (neg b y hy)).ne')).of_le (by simp)
  have rC : ContDiffOn ℝ 1 (actualHorizontalChartDensity (A.metric b)) O := by
    have E : ContDiffOn ℝ ∞ (actualHorizontalChartDensity (A.metric b)) O :=
      (actualMatrix_det_contDiffOn O (A.metric b) (A.metricSmooth b)).sqrt
        (fun y hy=>(A.metricPositive b y hy).ne')
    exact E.of_le (by simp)
  have F : ContDiffOn ℝ 1
      (fun y=>(Real.sqrt (-(h y).det)*B y/Real.sqrt (P₀ y))/
        actualHorizontalChartDensity (A.metric b) y) O :=
    ((dC.mul BC).div (Pc.sqrt (fun y hy=>(P b y hy).ne'))
      (fun y hy=>(Real.sqrt_pos.mpr (P b y hy)).ne')).div rC
        (fun y hy=>(Real.sqrt_pos.mpr (A.metricPositive b y hy)).ne')
  apply F.congr
  intro y hy
  unfold actualFillingRegisteredGraphCurrent actualFillingFixedDensityGraphCurrent
  have H := stationaryGraphFlux_original_formula (G b) (p b) (r b y) i (neg b y hy)
  exact congrArg (fun s : ℝ=>s/actualHorizontalChartDensity (A.metric b) y) H

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_registered_nonlinear_current_is_true_C1