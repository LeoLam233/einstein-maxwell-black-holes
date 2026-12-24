import TOD6_OTHER_END_ACTUAL_FORWARD_ARRIVAL_CORE_R2
import TOD6_OTHER_END_ACTUAL_BACKWARD_ARRIVAL_CORE
import DOC_ACTUAL_PROJECTED_CONNECTOR_DIAMOND
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The two actual causal sphere thresholds cut out a compact set
inside the original communication domain. This includes the last
arrival points needed for their true boundary area estimates. -/
theorem ClassificationInput.other_end_actual_double_arrival_window_compact
    (H : ClassificationInput (M:=M) (S:=S))
    (x : SpaceModel) (hx : H.R < ‖x‖) (B : Set H.outside)
    (hB : IsCompact B) (hne : B.Nonempty) (hTail : ∀ q ∈ B, q.val ∈ endTail H.selectedEnd.ι H.R)
    (t : ℝ) :
    IsCompact {p : H.outside | H.otherEndActualForwardArrival B p ≤ t ∧
      H.otherEndActualBackwardArrival B p ≤ t} := by
  let φ := stationaryRestriction H.flow H.outside H.outside_stationary
  let A := H.otherEndActualForwardArrival B
  let C := H.otherEndActualBackwardArrival B
  obtain ⟨hA,hAA⟩ := H.other_end_actual_forward_arrival_continuous_and_attained x hx B hB hne hTail
  obtain ⟨hC,hCC⟩ := H.other_end_actual_backward_arrival_continuous_and_attained x hx B hB hne hTail
  let D := {p : H.outside | A p ≤ t ∧ C p ≤ t}
  have hc : IsClosed D := (isClosed_le hA continuous_const).inter (isClosed_le hC continuous_const)
  have hF : Continuous (fun z : ℝ × H.outside => φ z.1 z.2) :=
    continuous_snd.comp H.actualOrbitActionMap_continuous
  have hT (s : ℝ) : Continuous (φ s) := hF.comp (continuous_const.prodMk continuous_id)
  let K := φ (-t) '' B ∪ φ t '' B
  have hK : IsCompact K := (hB.image (hT (-t))).union (hB.image (hT t))
  obtain ⟨U,hU,hCov⟩ := H.actualProjectedConnectors_compactDiamond x hx K hK
  refine hU.of_isClosed_subset hc ?_
  intro p hp
  obtain ⟨q,hq,hqC⟩ := (hAA t p).2.mp hp.1
  obtain ⟨r,hr,hrC⟩ := (hCC t p).2.mp hp.2
  exact hCov (φ (-t) r) (Or.inl ⟨r,hr,rfl⟩) (φ t q) (Or.inr ⟨q,hq,rfl⟩) p hrC hqC

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_double_arrival_window_compact