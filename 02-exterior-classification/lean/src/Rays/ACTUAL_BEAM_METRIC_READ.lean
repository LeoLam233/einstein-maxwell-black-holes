import RAY_ACTUAL_BEAM_PHASE_JET_R2

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
noncomputable section
variable (H : ClassificationInput (M:=M) (S:=S)) {p : M}
    {F : ℝ × SpaceModel → GeodesicState} {b : ℝ × SpaceModel}

theorem beamPosition_written (hp : (F b).1 ∈ (extChartAt STModel p).target) (u : SpaceModel) :
    chartForward p (phaseOut p (F b)).1 (beamPositionCLM p F b u) =
      ((fderiv ℝ F b) (0,u)).1 := by
  change chartForward p (phaseOut p (F b)).1
    (chartBackward p (phaseOut p (F b)).1 ((fderiv ℝ F b (0,u)).1)) = _
  exact chartForward_backward p (phaseOut p (F b)).1 ((extChartAt STModel p).map_target hp) _

theorem beamCov_written (hp : (F b).1 ∈ (extChartAt STModel p).target) (u : SpaceModel) :
    chartForward p (phaseOut p (F b)).1 (H.beamCovCLM p F b u) =
      covVariation (coordTensor H.g p) (F b) (fderiv ℝ F b (0,u)) := by
  change chartForward p (phaseOut p (F b)).1
    (chartBackward p (phaseOut p (F b)).1
      (covVariation (coordTensor H.g p) (F b) (fderiv ℝ F b (0,u)))) = _
  exact chartForward_backward p (phaseOut p (F b)).1 ((extChartAt STModel p).map_target hp) _

/-- Physical pairing and the corresponding Gram pairing in the same
ray chart. The coordinate point really is the output of that beam. -/
theorem beam_metric_read (hp : (F b).1 ∈ (extChartAt STModel p).target)
    (u v : SpaceTimeModel) :
    chartB (coordTensor H.g p) (F b).1
      (chartForward p (phaseOut p (F b)).1 u) (chartForward p (phaseOut p (F b)).1 v) =
        H.g (phaseOut p (F b)).1 u v := by
  have hc : extChartAt STModel p (phaseOut p (F b)).1 = (F b).1 :=
    congrArg Prod.fst (phaseIn_out p hp)
  let y := (phaseOut p (F b)).1
  have hy : y ∈ (extChartAt STModel p).source := (extChartAt STModel p).map_target hp
  change chartB (coordTensor H.g p) (F b).1 (chartForward p y u) (chartForward p y v) = H.g y u v
  calc
    _ = chartB (coordTensor H.g p) (extChartAt STModel p y)
        (chartForward p y u) (chartForward p y v) :=
      congrArg (fun z => chartB (coordTensor H.g p) z (chartForward p y u) (chartForward p y v)) hc.symm
    _ = H.g y (chartBackward p y (chartForward p y u)) v :=
      chartB_read_right H.g p y hy _ _
    _ = _ := congrArg (fun w => H.g y w v) (chartBackward_forward p y hy u)

end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.beamPosition_written
#print axioms EMClassification.ClassificationInput.beamCov_written
#print axioms EMClassification.ClassificationInput.beam_metric_read
