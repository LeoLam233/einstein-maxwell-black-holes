import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_C2_REGISTERED_PRESSURE_COVARIANCE_R4
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HOLDER_ACTUAL_PRESSURE_JETS_R4

/-! The pressure coefficient of the compact same-graph
variational inverse inherits true C∞ from the same smooth
height differential and the originally written stationary g. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix TopologicalSpace
open EMClassification.Tod3.SwitchedFlux EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
variable {B : Type*} [TopologicalSpace B]

theorem ActualFillingC2RegisteredGraphData.written_pressure_smooth_of_same_slope
    {A : ActualSpatialMetricAtlas B} (U : ActualFillingC2RegisteredGraphData A)
    (S : ∀ p i,ContDiffOn ℝ ∞ (fun y=>U.slope p (U.read p y) i) (A.chart p).target)
    (p : B) : ContDiffOn ℝ ∞ (U.writtenPressure p) (A.chart p).target := by
  let O := (A.chart p).target
  let G := fun y=>U.G p (U.read p y)
  let Q := fun y=>(G y)⁻¹
  let v := fun y=>U.slope p (U.read p y)
  have qC (i j : Ix4) : ContDiffOn ℝ ∞ (fun y=>Q y i j) O :=
    actualMatrix_inverse_coefficient_contDiffOn O G (U.metricSmooth p)
      (fun y Y=>(U.negative p y Y).ne) i j
  have sumC (f : Ix3→SpaceModel→ℝ) (F : ∀ k,ContDiffOn ℝ ∞ (f k) O) :
      ContDiffOn ℝ ∞ (fun x=>∑ k : Ix3,f k x) O := by
    simpa only [Fin.sum_univ_three] using ((F 0).add (F 1)).add (F 2)
  have C₁ : ContDiffOn ℝ ∞ (fun y=>∑ j : Ix3,Q y 0 j.succ*v y j) O :=
    sumC _ (fun j=>(qC 0 j.succ).mul (S p j))
  have C₂ : ContDiffOn ℝ ∞ (fun y=>∑ i : Ix3,∑ j : Ix3,Q y i.succ j.succ*v y i*v y j) O :=
    sumC _ (fun i=>sumC _ (fun j=>((qC i.succ j.succ).mul (S p i)).mul (S p j)))
  change ContDiffOn ℝ ∞ (fun y=>0-Q y 0 0+2*(∑ j : Ix3,Q y 0 j.succ*v y j)-
    (∑ i : Ix3,∑ j : Ix3,Q y i.succ j.succ*v y i*v y j)) O
  exact ((contDiffOn_const.sub (qC 0 0)).add (contDiffOn_const.mul C₁)).sub C₂

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ActualFillingC2RegisteredGraphData.written_pressure_smooth_of_same_slope
