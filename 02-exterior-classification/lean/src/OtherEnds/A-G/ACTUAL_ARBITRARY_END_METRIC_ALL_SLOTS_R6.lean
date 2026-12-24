import TOD2_ANY_END_KID_01_R2
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The full metric comparison on any actual end of the original cut
uses the written derivative of that end, at any admissible target
ambient chart. No causal hypothesis on the stationary field is used. -/
theorem ClassificationInput.other_end_induced_metric_all_actual_slots
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (m : M) (x : SpaceModel) (hx : E.R₀ < ‖x‖)
    (hm : E.ι x ∈ (extChartAt STModel m).source) (u v : SpaceModel) :
    immersionMetric (coordTensor H.g m) ((extChartAt STModel m) ∘ E.ι) x u v =
      endMatrixPair (endH H.g E.ι x) u v := by

  have hU : IsOpen {x : SpaceModel | E.R₀ < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have hs := E.smooth.contMDiffAt (hU.mem_nhds hx)
  have hAll (i j : Ix3) := endH_read_in_chart H.g E.ι m hm hs i j
  have hEq : endH H.g E.ι x = fun i j => immersionMetric (coordTensor H.g m)
      ((extChartAt STModel m) ∘ E.ι) x (endUnitAxis i) (endUnitAxis j) :=
    funext fun i => funext fun j => hAll i j
  rw [hEq]
  let J := (extChartAt STModel m) ∘ E.ι
  exact (endMatrixPair_pullback (chartB (coordTensor H.g m) (J x))
    (fderiv ℝ J x) u v).symm

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_induced_metric_all_actual_slots

