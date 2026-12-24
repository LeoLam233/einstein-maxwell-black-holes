import integration_tod3.RestActualNoInnerPhysicalHorizon
import integration_tod3.RestActualZeroMassStationaryParallel

/-! The genuine original graph N=1 and Q=0 produce the parallel
unit-lapse chart book consumed by the ambient first-boundary
argument. No independently assigned normal field enters. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

def RestMassActualAtlasFoliationChart.ambientParallelChartFromZeroMass
    {Y : Type*} [TopologicalSpace Y] {A : ActualSpatialMetricAtlas Y} {N Q : Y→ℝ} {p : Y}
    (C : RestMassActualAtlasFoliationChart A N Q p)
    (hDim : Module.finrank ℝ SpaceTimeModel=4) (N1 : ∀ y,N y=1) (Q0 : ∀ y,Q y=0)
    (written : MapsTo restActualGraphProjection C.U (A.chart p).target)
    (stat : ∀ y∈C.U,C.W.metric y=C.W.metric (restTimeWrittenSlice C.τ (restActualGraphProjection y)))
    (l : C.W.lapse=restMassTrueGraphLapse C.W.metric)
    (n : C.W.normal=restMassTrueGraphNormal C.W.metric)
    (G : Cov2) (τ : SpaceTimeModel→ℝ) (U : Set SpaceTimeModel) (f : SpaceTimeModel→SpaceTimeModel)
    (Ou : IsOpen U) (baseReads : EqOn G (actualCoordinatePull f C.W.metric) U)
    (map : MapsTo f U C.U) (smooth : ∀ y∈U,ContDiffAt ℝ 2 f y)
    (unit : ∀ y∈U,IsUnit (actualChartJacobian f y).det) (time : EqOn τ (fun y=>f y 0) U) :
    RestActualAdaptedParallelUnitLapseChart G τ := by
  have E := C.zero_mass_parallel_in_all_same_stationary_slices hDim N1 Q0 written stat l n
  exact {
    U := U
    O := C.U
    W := C.W
    f := f
    openU := Ou
    baseReads := baseReads
    image := map
    smooth := smooth
    unit := unit
    clock := time
    lapseOne := fun z hz=>(E z hz).1
    normalParallel := fun z hz=>(E z hz).2 }

#print axioms RestMassActualAtlasFoliationChart.ambientParallelChartFromZeroMass
end
end EMClassification.Tod3.RestHarmonic
