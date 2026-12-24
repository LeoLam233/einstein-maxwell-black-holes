import RAY_ACTUAL_PHASE_RECHART_SMOOTH
import RAY_ACTUAL_BACKWARD_GERM_R4

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
noncomputable section
variable {H : ClassificationInput (M:=M) (S:=S)}
    {p p' q : M} {a : BeamCoordinates} {f : BeamCoordinates → GeodesicState}

theorem BackwardGerm.rechartOutput (h : H.BackwardGerm p q a f)
    (hp' : (phaseOut p (f a)).1 ∈ (extChartAt STModel p').source) :
    H.BackwardGerm p' q a (stateMap (H.rechart p p') ∘ f) := by
  have hp := h.flight.self_of_nhds.1
  have hs : ContinuousAt (fun b => (phaseOut p (f b)).1) a :=
    ((continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds hp)).comp
      (f:=Prod.fst ∘ f) h.smooth.continuousAt.fst
  refine ⟨(H.rechart_phase_contDiffAt p p' hp hp').comp a h.smooth,?_⟩
  filter_upwards [h.flight, hs.eventually ((isOpen_extChartAt_source p').eventually_mem hp')]
      with b hb hb'
  rw [comp_apply,H.rechart_phase_val _ _ hb.1 hb']
  rw [phaseOut_in _ hb']
  exact ⟨(extChartAt STModel p').map_source hb',hb.2⟩

end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.BackwardGerm.rechartOutput

