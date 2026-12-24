import TOD6_OTHER_END_ACTUAL_LABELS_SAME_MARKED_COORDINATES_CONTINUOUS_R2
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))
local notation "X" => OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)

/-- The real far-boundary carrier used by a projected disk is a closed
labeled annulus. It includes ordinary and corner labels, but no exterior
interior labels or labels from an unrelated cut component. -/
def otherEndActualBoundaryCarrier
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x₀ : H.outside) (r R : ℝ) : Set X :=
  {l | l.point ∈ E.ι '' {x : SpaceModel | r ≤ ‖x‖ ∧ ‖x‖ ≤ R}} ∩
    closure {l : X | ∃ p ∈ H.cutComponent x₀, l.point = p.val} ∩
    {l | l.point ∉ H.outside}

theorem other_end_actual_same_component_boundary_carrier_closed_marked
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x₀ : H.outside) (r R : ℝ) (hr : E.R₀ < r) (hOpen : IsOpen H.outside) :
    let K := H.otherEndActualBoundaryCarrier E x₀ r R
    IsClosed K ∧ ∃ G : X → SpaceModel, ContinuousOn G K ∧
      ∀ l ∈ K, r ≤ ‖G l‖ ∧ ‖G l‖ ≤ R ∧ l.point = E.ι (G l) := by
  intro K
  let _ : T2Space M := H.hausdorff
  let _ : T2Space X := H.original_exterior_actual_separated_completion_is_Hausdorff
  have hA := (H.other_end_actual_original_labels_over_closed_annulus_compact E r R hr).isClosed
  have hB : IsClosed {l : X | l.point ∉ H.outside} := hOpen.isClosed_compl.preimage
    OriginalExteriorSideGerm.point_continuous
  have hK : IsClosed K := (hA.inter isClosed_closure).inter hB
  obtain ⟨G,hGC,hMem⟩ := H.other_end_actual_labels_have_continuous_same_marked_coordinates E K
    (fun l hl => by
      obtain ⟨y,hy,hY⟩ := hl.1.1
      exact ⟨y,hr.trans_le hy.1,hY.symm⟩)
  refine ⟨hK,G,hGC,?_⟩
  intro l hl
  obtain ⟨y,hy,hY⟩ := hl.1.1
  obtain ⟨hFar,hRead⟩ := hMem l hl
  have hEq : G l = y := congrArg Subtype.val (E.embedded.injective (a₁:=⟨G l,hFar⟩)
    (a₂:=⟨y,hr.trans_le hy.1⟩) (hRead.symm.trans hY.symm))
  exact ⟨by simpa only [hEq] using hy.1,by simpa only [hEq] using hy.2,hRead⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_same_component_boundary_carrier_closed_marked
