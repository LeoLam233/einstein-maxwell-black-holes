import DOC_ACTUAL_FIXED_END_COMPACT_BRACKET_R2
import DOC_ACTUAL_TAIL_QUOTIENT_OPEN_R2
import DOC_CAUSAL_RESTRICTION_R2

open Set
open scoped Manifold
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- One actual compact diamond contains all relative connectors between the
two compact endpoint families; there is no compactness assertion for an
infinite covering preimage. -/
theorem ClassificationInput.actualProjectedConnectors_compactDiamond
    (H : ClassificationInput (M:=M) (S:=S)) (x : SpaceModel) (hx : H.R < ‖x‖)
    (K : Set H.outside) (hK : IsCompact K) :
    ∃ D : Set H.outside, IsCompact D ∧ ∀ p ∈ K, ∀ q ∈ K, ∀ r : H.outside,
      CausalIn H.g H.timeDirection H.outside p r →
      CausalIn H.g H.timeDirection H.outside r q → r ∈ D := by
  obtain ⟨a,b,hbr⟩ := H.actualFixedEndCompactBracket x hx K hK
  let label : H.FarLabel := ⟨x,hx⟩
  let p₀ : H.outside := (H.actualTailCut label).val
  let l : H.outside := stationaryRestriction H.flow H.outside H.outside_stationary a p₀
  let u : H.outside := stationaryRestriction H.flow H.outside H.outside_stationary b p₀
  have hp₀ : p₀.val = H.selectedEnd.ι x := H.actualTailCut_val label
  have hl : l.val = H.flow.eval a (H.selectedEnd.ι x) := by
    change H.flow.eval a p₀.val = _
    rw [hp₀]
  have hu : u.val = H.flow.eval b (H.selectedEnd.ι x) := by
    change H.flow.eval b p₀.val = _
    rw [hp₀]
  let D : Set H.outside := {r | CausalIn H.g H.timeDirection H.outside l r ∧
    CausalIn H.g H.timeDirection H.outside r u}
  refine ⟨D,H.globally_hyperbolic.2 l u,?_⟩
  intro p hp q hq r hpr hrq
  have hbefore : Chronological H.g H.timeDirection l.val p.val := by
    rw [hl]
    exact (hbr p hp).1
  have hafter : Chronological H.g H.timeDirection q.val u.val := by
    rw [hu]
    exact (hbr q hq).2
  let E := saturation H.flow (endTail H.selectedEnd.ι H.R)
  have hbefore' : CausalIn H.g H.timeDirection H.outside l p :=
    chronological_to_relative_actual H.g H.timeDirection E hbefore l.property p.property
  have hafter' : CausalIn H.g H.timeDirection H.outside q u :=
    chronological_to_relative_actual H.g H.timeDirection E hafter q.property u.property
  exact ⟨hbefore'.trans hpr,hrq.trans hafter'⟩
end EMClassification

#print axioms EMClassification.ClassificationInput.actualProjectedConnectors_compactDiamond
