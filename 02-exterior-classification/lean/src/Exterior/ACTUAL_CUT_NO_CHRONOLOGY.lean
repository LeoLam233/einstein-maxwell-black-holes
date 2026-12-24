import DOC_STATIONARY_CLOCK_R2
import DOC_ACTUAL_RELATIVE_CAUSAL_ANTISYMM
import DOC_SET_GEOMETRY_R2

open Set
open scoped Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The actual cut has no chronological pair, including identical
points. Acausality identifies the projected endpoints, while strict
causality of the original exterior rules out a strict loop there. -/
theorem ClassificationInput.actualCut_noChronology
    (H : ClassificationInput (M:=M) (S:=S)) {p q : H.outside}
    (hp : p ∈ H.cutInExterior) (hq : q ∈ H.cutInExterior) :
    ¬ Chronological H.g H.timeDirection p.val q.val := by
  intro h
  let A := saturation H.flow (endTail H.selectedEnd.ι H.R)
  have hj : CausalIn H.g H.timeDirection H.outside p q :=
    chronological_to_relative_actual H.g H.timeDirection A h p.property q.property
  have ha := actualRelativeCausal_to_ambient H.g H.timeDirection H.outside hj
  have he : p = q := Subtype.ext (H.cut.acausal p.val hp q.val hq ha)
  subst q
  exact H.outside_chronological_irrefl p h

end EMClassification

#print axioms EMClassification.ClassificationInput.actualCut_noChronology
