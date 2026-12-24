import DOC_ACTUAL_PROPER_FREE_ACTION_R2
import DOC_ORIGINAL_ACTUAL_TAIL_R2
import Mathlib.Geometry.Manifold.HasGroupoid

open Set
open scoped Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The base of the path-class cover is the actual open subtype of
the physical manifold, with its genuine restricted coordinate atlas. -/
@[instance_reducible] noncomputable def ClassificationInput.actualExterior_charted
    (H : ClassificationInput (M:=M) (S:=S)) : ChartedSpace SpaceTimeModel H.outside :=
  let O : TopologicalSpace.Opens M := ⟨H.outside,H.actualOutside_isOpen⟩
  TopologicalSpace.Opens.instChartedSpace (H := SpaceTimeModel) O

theorem ClassificationInput.actualExterior_firstCountable
    (H : ClassificationInput (M:=M) (S:=S)) : FirstCountableTopology H.outside := by
  let _ : SecondCountableTopology M := H.secondCountable
  infer_instance

theorem ClassificationInput.actualExterior_pathConnected
    (H : ClassificationInput (M:=M) (S:=S)) : PathConnectedSpace H.outside :=
  H.outside_actualPathConnected

end EMClassification

#print axioms EMClassification.ClassificationInput.actualExterior_charted
#print axioms EMClassification.ClassificationInput.actualExterior_firstCountable
#print axioms EMClassification.ClassificationInput.actualExterior_pathConnected
