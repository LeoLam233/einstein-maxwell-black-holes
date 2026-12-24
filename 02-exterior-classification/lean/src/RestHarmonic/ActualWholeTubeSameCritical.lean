import integration_tod3.RestActualHarmonicAdaptedTube
import integration_tod3.RestActualOriginalReceiptMassUnits

/-! The actual whole harmonic tube uses the same 18 native functions
as its fixed original solved slice. Its adapted metric is invariant
under time translations at fixed *actual* spatial labels. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem rest_mass_actual_adapted_whole_tube_metric_is_constant_on_spatial_fiber
    {R : ℝ} (C : RestActualStationaryChart (normActualRestPhysicalFarCoordinates R))
    (v : SpaceModel→ℝ) (x : SpaceTimeModel) (xR : x∈normActualRestPhysicalFarCoordinates R)
    (hv : DifferentiableAt ℝ v (restActualGraphProjection x)) (τ : ℝ) :
    let y := restActualGraphProjection x
    let G := restActualOriginalAdaptedMetric C v
    G x=G (restTimeWrittenSlice τ y) := by
  intro y G
  let φ := restActualGraphTimeShear v
  let b := restTimeWrittenSlice τ y
  have hy : R<‖y‖ := by
    unfold y
    rw [rest_mass_actual_harmonic_true_graph_projection_eq_spatial]
    exact xR
  have xb : restActualGraphProjection b=y := rest_actual_graph_projection_slice τ y
  have hx : restTimeWrittenSlice (x 0) y=x := by
    rw [show y=normOriginalRestDensitySpatialCL x from rest_mass_actual_harmonic_true_graph_projection_eq_spatial x]
    exact rest_mass_actual_written_time_and_space_reconstitute_same_point x
  have Z₁ : φ x=restTimeWrittenSlice (x 0+v y) y := by
    calc
      φ x=φ (restTimeWrittenSlice (x 0) y) := congrArg φ hx.symm
      _=_ := rest_actual_graph_time_shear_really_translates v (x 0) y
  have Z₂ : φ b=restTimeWrittenSlice (τ+v y) y :=
    rest_actual_graph_time_shear_really_translates v τ y
  have U (t : ℝ) (_ : t∈uIcc (τ+v y) (x 0+v y)) :
      restTimeWrittenSlice t y∈normActualRestPhysicalFarCoordinates R := by
    change R<‖normOriginalRestDensitySpatialCL (restTimeWrittenSlice t y)‖
    rw [rest_mass_actual_harmonic_slice_density_projection]
    exact hy
  have E := rest_actual_graph_original_metric_constant_along_true_time_fiber C y (τ+v y) (x 0+v y) U
  have J₁ : actualChartJacobian φ x=
      normRestStationaryShear (fun i=>normCutSpatialPartial v y i) :=
    rest_actual_graph_time_shear_true_Jacobian v x hv
  have J₂ : actualChartJacobian φ b=
      normRestStationaryShear (fun i=>normCutSpatialPartial v y i) := by
    rw [rest_actual_graph_time_shear_true_Jacobian v b (xb.symm ▸ hv),xb]
  change (actualChartJacobian φ x).transpose*C.metric (φ x)*actualChartJacobian φ x=
    (actualChartJacobian φ b).transpose*C.metric (φ b)*actualChartJacobian φ b
  rw [J₁,J₂,Z₁,Z₂,E]

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def restMassActualWholeTubeCriticalData
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (R : ℝ) (RD : D.cutRadius≤R) :
    RestActualCriticalPhysicalData
      (restMassActualSameOriginalWholeStationaryShear H τ D R RD).toPhysicalChart τ D.cutRadius where
  radius := D.critical.radius
  radius_pos := D.critical.radius_pos
  radius_gt_original := D.critical.radius_gt_original
  initialPrice := D.critical.initialPrice
  sourcePrice := D.critical.sourcePrice
  initial := D.critical.initial
  critical := D.critical.critical

theorem rest_mass_actual_whole_tube_has_same_ADM
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (R : ℝ) (RD : D.cutRadius≤R) :
    let C := (restMassActualSameOriginalWholeStationaryShear H τ D R RD).toPhysicalChart
    Tendsto (normOriginalADMSphereMass (normActualMetricOnRestCut C τ)) atTop (𝓝 D.sameADMMass) := D.adm

#print axioms rest_mass_actual_adapted_whole_tube_metric_is_constant_on_spatial_fiber
#print axioms restMassActualWholeTubeCriticalData
#print axioms rest_mass_actual_whole_tube_has_same_ADM
end
end EMClassification.Tod3.RestHarmonic
