import integration_tod3.StationaryActualCoordinateExterior
import integration_tod3.RestActualSpatialClosedTwoVector
import integration_tod3.RestActualOriginalGraphTimeShear
import integration_tod3.RestActualFoliationVolume

/-! Transport a genuinely closed four-dimensional two-form to an
actual spatial chart via its actual immersion. A zero-rank time
column is harmless: use the already proved naturality with the
true (possibly non-invertible) 4D extension by the spatial
projection, then read the three genuine spatial derivative slots. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford ChartCovariance StationaryRicci Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

def restMassActualSpatialPullTwo (P : SpaceModel→SpaceTimeModel) (B : Cov2) : SpatialCov2 :=
  fun x=>restMassPhysicalSpatialBlock (actualCoordinatePull (P ∘ restActualGraphProjection) B)
    (restTimeWrittenSlice 0 x)

theorem rest_mass_actual_spatial_pull_two_reads_true_jacobian
    (P : SpaceModel→SpaceTimeModel) (B : Cov2) (x : SpaceModel)
    (hP : DifferentiableAt ℝ P x) (i j : Ix3) :
    restMassActualSpatialPullTwo P B x i j=
      chartB B (P x) (fderiv ℝ P x (endUnitAxis i)) (fderiv ℝ P x (endUnitAxis j)) := by
  let z := restTimeWrittenSlice 0 x
  let π := restActualGraphProjection
  let f := P ∘ π
  let J := actualChartJacobian f z
  have r : π z=x := rest_actual_graph_projection_slice 0 x
  have Pf : HasFDerivAt P (fderiv ℝ P x) (π z) := r.symm ▸ hP.hasFDerivAt
  have D := Pf.comp z π.hasFDerivAt
  have E (a : Ix4) (k : Ix3) : J a k.succ=(fderiv ℝ P x (endUnitAxis k)) a := by
    unfold J
    rw [actual_axis_jacobian f z D.differentiableAt]
    rw [D.fderiv]
    change (fderiv ℝ P x (π (eAxis k.succ))) a=_
    rw [rest_actual_graph_projection_axes]
  change (J.transpose*B (f z)*J) i.succ j.succ=_
  have fz : f z=P x := congrArg P r
  rw [fz,chartB_eval]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _=>Finset.sum_congr rfl (fun _ _=>by rw [E,E]; ring))

theorem rest_mass_actual_spatial_pull_commutes_closed_two_on_physical_section
    (P : SpaceModel→SpaceTimeModel) (B : Cov2) (x : SpaceModel)
    (hP : ContDiffAt ℝ 2 P x) (hB : MetricJetAt B (P x))
    (alt : (B (P x)).transpose= -B (P x))
    (cl : exteriorDerivative B (P x)=0) :
    (∑ i : Ix3,normCutSpatialPartial
      (fun y=>restActualSpatialCyclicDensity (restMassActualSpatialPullTwo P B y) i) x i)=0 := by
  let z := restTimeWrittenSlice 0 x
  let π := restActualGraphProjection
  let f := P ∘ π
  let b := actualCoordinatePull f B
  have r : π z=x := rest_actual_graph_projection_slice 0 x
  have fz : f z=P x := congrArg P r
  have hPf : ContDiffAt ℝ 2 P (π z) := r.symm ▸ hP
  have fC : ContDiffAt ℝ 2 f z := hPf.comp z π.contDiff.contDiffAt
  have bD (i j : Ix4) : DifferentiableAt ℝ (fun y=>b y i j) z := by
    let J := actualChartJacobian f
    let G := B ∘ f
    have JD (i j : Ix4) := actual_chartJacobian_slot_C2 f z fC i j
    have GD (i j : Ix4) : DifferentiableAt ℝ (fun y=>G y i j) z :=
      ((show DifferentiableAt ℝ (fun y=>B y i j) (f z) from fz.symm ▸ hB i j).comp z
        (fC.differentiableAt (by decide)))
    have E (i j : Ix4) : DifferentiableAt ℝ (fun y=>(J y).transpose i j) z := JD j i
    exact actual_matrixChartDiff_mul (fun y=>(J y).transpose*G y) J z
      (fun i j=>actual_matrixChartDiff_mul _ _ z E GD i j) JD i j
  have R (a i j : Ix3) :
      normCutSpatialPartial (fun y=>restMassActualSpatialPullTwo P B y i j) x a=
        chartPartial (fun y=>b y i.succ j.succ) z a.succ := by
    let F := fun y=>b y i.succ j.succ
    have D := (bD i.succ j.succ).hasFDerivAt.comp x (rest_time_written_slice_hasFDerivAt 0 x)
    change normCutSpatialPartial (F ∘ restTimeWrittenSlice 0) x a=_
    unfold normCutSpatialPartial chartPartial
    rw [D.fderiv,ContinuousLinearMap.comp_apply]
    have E : restSpatialToSpaceTime (endUnitAxis a)=eAxis a.succ := by
      apply PiLp.ext
      intro i
      refine Fin.cases ?_ (fun j=>?_) i
      · change 0=(eAxis a.succ) 0
        simp [eAxis,Ne.symm (Fin.succ_ne_zero a)]
      · change endUnitAxis a j=(eAxis a.succ) j.succ
        simp [endUnitAxis,eAxis,eq_comm]
    rw [E]
  have H := actual_coordinate_exteriorDerivative_pull B f z fC
    (show MetricJetAt B (f z) from fz.symm ▸ hB)
    (show (B (f z)).transpose= -B (f z) from fz.symm ▸ alt) (1:Ix4) 2 3
  rw [fz,cl] at H
  unfold coordinatePullThree at H
  simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero] at H
  simp only [Fin.sum_univ_three,restActualSpatialCyclicDensity,R]
  change exteriorDerivative b z (1:Ix4) 2 3=0
  exact H

#print axioms rest_mass_actual_spatial_pull_two_reads_true_jacobian
#print axioms rest_mass_actual_spatial_pull_commutes_closed_two_on_physical_section
end
end EMClassification.Tod3.RestHarmonic
