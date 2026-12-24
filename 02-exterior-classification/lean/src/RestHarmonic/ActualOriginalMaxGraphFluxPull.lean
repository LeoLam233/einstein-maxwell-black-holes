import integration_tod3.RestActualOriginalMaxGraphShearAlgebra
import integration_tod3.RestActualMetricProducedFoliationNormal

/-! The original graph's true written variational flux is the
constant-height graph flux in its genuinely adapted chart.
This gives the actual maximality receipt even where the original
stationary Killing vector is not timelike. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford ChartCovariance StationaryRicci Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

def restMassActualOriginalWrittenSlope (v : SpaceModel→ℝ) : GraphSlopeField :=
  fun z i=>normCutSpatialPartial v (restActualGraphProjection z) i

theorem rest_mass_actual_graph_time_shear_keeps_true_spatial_projection
    (v : SpaceModel→ℝ) (z : SpaceTimeModel) :
    restActualGraphProjection (restActualGraphTimeShear v z)=restActualGraphProjection z := by
  unfold restActualGraphTimeShear
  rw [map_add,map_smul,rest_actual_graph_projection_axis0,smul_zero,add_zero]

theorem rest_mass_actual_graph_shear_reads_original_maximal_flux
    (G : Cov2) (v : SpaceModel→ℝ) (x : SpaceTimeModel)
    (Dv : DifferentiableAt ℝ v (restActualGraphProjection x))
    (D : IsUnit (G (restActualGraphTimeShear v x)).det)
    (sym : (G (restActualGraphTimeShear v x)).transpose=G (restActualGraphTimeShear v x)) :
    let G' := actualCoordinatePull (restActualGraphTimeShear v) G
    let z := restActualGraphTimeShear v x
    let p := restMassActualOriginalWrittenSlope v
    stationaryGraphPressure G' 0 x=stationaryGraphPressure G p z ∧
      ∀ i : Ix3,stationaryGraphSpatialFlux G' 0 x i=stationaryGraphSpatialFlux G p z i := by
  let G' := actualCoordinatePull (restActualGraphTimeShear v) G
  let z := restActualGraphTimeShear v x
  let p := restMassActualOriginalWrittenSlope v
  let d := p z
  let l := actualFillingTimeGraphConormal d
  have pZ : p z=p x := by
    unfold p restMassActualOriginalWrittenSlope z
    rw [rest_mass_actual_graph_time_shear_keeps_true_spatial_projection]
  have J : actualChartJacobian (restActualGraphTimeShear v) x=normRestStationaryShear d := by
    rw [rest_actual_graph_time_shear_true_Jacobian v x Dv,show (fun i=>normCutSpatialPartial v
      (restActualGraphProjection x) i)=p x from rfl,←pZ]
  have T := rest_mass_actual_graph_generic_shear_conormal_and_volume (G z) D d
  have gP : G' x=(normRestStationaryShear d).transpose*G z*normRestStationaryShear d := by
    unfold G' actualCoordinatePull
    rw [J]
  have det : (G' x).det=(G z).det := by rw [gP]; exact T.1
  have inv00 : (G' x)⁻¹ 0 0=l ⬝ᵥ ((G z)⁻¹.mulVec l) := by rw [gP]; exact T.2.1
  have invS (i : Ix3) : (G' x)⁻¹ i.succ 0=((G z)⁻¹.mulVec l) i.succ := by rw [gP]; exact T.2.2 i
  have iSy : ((G z)⁻¹).transpose=(G z)⁻¹ := by
    have P := congrArg Matrix.transpose (Matrix.mul_nonsing_inv (G z) D)
    rw [Matrix.transpose_mul,sym,Matrix.transpose_one] at P
    exact (Matrix.inv_eq_left_inv P).symm
  have Q := actualFilling_true_pressure_same_full_conormal_quadratic G p z iSy
  have Eq : stationaryGraphPressure G' 0 x=stationaryGraphPressure G p z := by
    have E : stationaryGraphPressure G' 0 x= -((G' x)⁻¹ 0 0) := by
      unfold stationaryGraphPressure
      simp
    rw [E,inv00]
    exact Q.symm
  have ρ : chartVolumeDensity G' x=chartVolumeDensity G z := by
    unfold chartVolumeDensity
    rw [det]
  refine ⟨Eq,?_⟩
  intro i
  rw [actualFilling_true_spatial_flux_same_full_conormal_raised G p z i]
  unfold stationaryGraphSpatialFlux stationaryGraphNormalCoord
  change chartVolumeDensity G' x*
      (((∑ j : Ix3,(G' x)⁻¹ i.succ j.succ*0)-(G' x)⁻¹ i.succ 0)/
      Real.sqrt (stationaryGraphPressure G' 0 x))=_
  simp only [mul_zero,Finset.sum_const_zero,zero_sub]
  rw [ρ,Eq,invS,←mul_div_assoc,mul_neg]

#print axioms rest_mass_actual_graph_time_shear_keeps_true_spatial_projection
#print axioms rest_mass_actual_graph_shear_reads_original_maximal_flux
end
end EMClassification.Tod3.RestHarmonic
