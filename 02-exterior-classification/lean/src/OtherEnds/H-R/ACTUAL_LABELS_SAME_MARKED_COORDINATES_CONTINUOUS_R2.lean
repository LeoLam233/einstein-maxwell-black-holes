import TOD6_OTHER_END_ACTUAL_ARBITRARY_MARKING_ANNULUS
import TOD6_OTHER_END_ACTUAL_SAME_COMPONENT_CORNER_LABELS_COMPACT_ANNULUS
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))
local notation "X" => OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)

/-- Canonical ambient return to the *same* marked cut coordinate, restricted
to genuine labels lying over the original marked site. The same cut
embedding, rather than a globally arbitrary right inverse, pays continuity. -/
theorem other_end_actual_labels_have_continuous_same_marked_coordinates
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (K : Set X)
    (hK : ∀ l ∈ K, ∃ y : SpaceModel, E.R₀ < ‖y‖ ∧ l.point = E.ι y) :
    ∃ G : X → SpaceModel, ContinuousOn G K ∧ ∀ l ∈ K,
      E.R₀ < ‖G l‖ ∧ l.point = E.ι (G l) := by
  classical
  let A := {x : SpaceModel // E.R₀ < ‖x‖}
  let I : K → A := fun l => ⟨Classical.choose (hK l.val l.property),
    (Classical.choose_spec (hK l.val l.property)).1⟩
  let E' : A → M := fun z => E.ι z.val
  have hI (l : K) : E' (I l) = l.val.point :=
    (Classical.choose_spec (hK l.val l.property)).2.symm
  have hEq : E' ∘ I = fun l : K => l.val.point := funext hI
  have hCI : Continuous I := E.embedded.isInducing.continuous_iff.mpr (by
    change Continuous (E' ∘ I)
    rw [hEq]
    exact OriginalExteriorSideGerm.point_continuous.comp continuous_subtype_val)
  let G : X → SpaceModel := fun l => if hl : l ∈ K then (I ⟨l,hl⟩).val else 0
  have hGI (l : K) : G l.val = (I l).val := dite_eq_left l.property
  refine ⟨G,?_,?_⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun l : K => G l.val)
    rw [funext hGI]
    exact continuous_subtype_val.comp hCI
  · intro l hl
    let q : K := ⟨l,hl⟩
    change E.R₀ < ‖G q.val‖ ∧ q.val.point = E.ι (G q.val)
    rw [hGI q]
    exact ⟨(I q).property,(hI q).symm⟩
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_labels_have_continuous_same_marked_coordinates
