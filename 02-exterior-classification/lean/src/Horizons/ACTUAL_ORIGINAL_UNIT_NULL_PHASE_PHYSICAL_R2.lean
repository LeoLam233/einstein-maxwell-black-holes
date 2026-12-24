import TOD6_HORIZON_ACTUAL_LOCAL_OBSERVER_PHASE_METRIC_READ
import TOD6_HORIZON_ACTUAL_GENUINE_PHASE_TOPOLOGY_R2

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The same physical future null auxiliary-unit phase over the
actual truncated cut. No coordinate upper or lower velocity bound
is part of the definition. -/
def ClassificationInput.originalAuxUnitNullPhysicalPhase
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M) → TVec x)
    (K : Set M) : Set (OriginalHorizonPhase M) :=
  {z | z.raw.1 ∈ K ∧
    horizon_auxiliary_observer_form (H.g z.raw.1) (V z.raw.1) z.raw.2 z.raw.2 = 1 ∧
    H.g z.raw.1 z.raw.2 z.raw.2 = 0 ∧ H.g z.raw.1 z.raw.2 (H.timeDirection z.raw.1) ≤ 0}

theorem ClassificationInput.original_aux_unit_null_phase_written_slots
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M) → TVec x)
    (p : M) (x : OriginalHorizonPhase M) (hx : x.raw.1 ∈ (extChartAt STModel p).source)
    (K : Set M) :
    x ∈ H.originalAuxUnitNullPhysicalPhase V K ↔
      x.raw.1 ∈ K ∧ H.originalAuxiliaryNullMetric V p (phaseIn p x.raw).1 (phaseIn p x.raw).2 (phaseIn p x.raw).2 = 1 ∧
      chartB (coordTensor H.g p) (phaseIn p x.raw).1 (phaseIn p x.raw).2 (phaseIn p x.raw).2 = 0 ∧
      chartB (coordTensor H.g p) (phaseIn p x.raw).1 (phaseIn p x.raw).2
        (writtenTime H.timeDirection p (phaseIn p x.raw).1) ≤ 0 := by
  unfold ClassificationInput.originalAuxUnitNullPhysicalPhase
  change (_ ∧ _ ∧ _ ∧ _) ↔ x.raw.1 ∈ K ∧
    H.originalAuxiliaryNullMetric V p (extChartAt STModel p x.raw.1)
      (chartForward p x.raw.1 x.raw.2) (chartForward p x.raw.1 x.raw.2) = 1 ∧
    chartB (coordTensor H.g p) (extChartAt STModel p x.raw.1)
      (chartForward p x.raw.1 x.raw.2) (chartForward p x.raw.1 x.raw.2) = 0 ∧
    chartB (coordTensor H.g p) (extChartAt STModel p x.raw.1)
      (chartForward p x.raw.1 x.raw.2) (writtenTime H.timeDirection p (extChartAt STModel p x.raw.1)) ≤ 0
  let y := x.raw.1
  let w : TVec y := x.raw.2
  have hA := H.original_auxiliary_null_metric_read_pair V p y hx w w
  have hOne := chartBackward_forward p y hx w
  have hG := (chartB_read_right H.g p y hx (chartForward p y w) w).trans
    (congrArg (fun v : TVec y => H.g y v w) hOne)
  have hT := (chartB_read_time H.g H.timeDirection p y hx (chartForward p y w)).trans
    (congrArg (fun v : TVec y => H.g y v (H.timeDirection y)) hOne)
  constructor
  · rintro ⟨hK,hU,hN,hS⟩
    exact ⟨hK,hA.trans hU,hG.trans hN,hT.le.trans hS⟩
  · rintro ⟨hK,hU,hN,hS⟩
    exact ⟨hK,hA.symm.trans hU,hG.symm.trans hN,hT.symm.le.trans hS⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_aux_unit_null_phase_written_slots
