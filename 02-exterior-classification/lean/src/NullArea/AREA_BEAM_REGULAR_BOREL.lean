import NULL_AREA_GRAPH_LOCAL_EXTENSION_R4
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Set Filter Function MeasureTheory
namespace EMClassification

/-- The determinant selecting regular open-ray parameters is Borel
even though the global endpoint map only has local smooth germs on
admitted parameters. -/
theorem nullArea_projectedDet_measurable (F : SpaceModel → SpaceModel) :
    Measurable (fun x => (fderiv ℝ F x).det) :=
  ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ F)

theorem nullArea_projectedRegular_measurable (F : SpaceModel → SpaceModel) {D : Set SpaceModel}
    (hD : MeasurableSet D) : MeasurableSet {x ∈ D | (fderiv ℝ F x).det ≠ 0} :=
  hD.inter (measurableSet_eq_fun (nullArea_projectedDet_measurable F) measurable_const).compl

end EMClassification
#print axioms EMClassification.nullArea_projectedDet_measurable
#print axioms EMClassification.nullArea_projectedRegular_measurable
