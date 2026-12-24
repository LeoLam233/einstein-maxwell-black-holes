import TOD4_CORNER_ACTUAL_S1_SIGNED_PIOLA_ATLAS_COMPAT_R3
import Mathlib.Topology.Maps.Proper.Basic

/-! A compact test in one true quotient chart has compact source
support by the properness of the original projection; its source
support stays strictly inside the chart preimage even at critical
points of the projection. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace
open scoped Topology
noncomputable section

theorem actualOriginalProjection_true_target_chart_compact_support_lifts_to_same_source
    {S Q : Type*} [TopologicalSpace S] [TopologicalSpace Q]
    (P : S→Q) (proper : IsProperMap P)
    (e : OpenPartialHomeomorph Q SpaceModel)
    (K : Set SpaceModel) (Kc : IsCompact K) (sub : K⊆e.target) :
    let L := P ⁻¹' (e.symm '' K)
    IsCompact L ∧ L⊆P ⁻¹' e.source ∧
      ∀ x : S,x∈L↔P x∈e.source ∧ e (P x)∈K := by
  intro L
  have B : IsCompact (e.symm '' K) := Kc.image_of_continuousOn (e.symm.continuousOn.mono sub)
  have m (x : S) : x∈L↔P x∈e.source ∧ e (P x)∈K := by
    change P x∈e.symm '' K↔_
    constructor
    · rintro ⟨y,Y,E⟩
      rw [←E,e.right_inv (sub Y)]
      exact ⟨e.map_target (sub Y),Y⟩
    · rintro ⟨X,Y⟩
      exact ⟨e (P x),Y,e.left_inv X⟩
  exact ⟨proper.isCompact_preimage B,fun x X=>(m x).mp X |>.1,m⟩

theorem actualOriginalProjection_true_chart_composition_has_same_point_on_target_overlap
    {S Q : Type*} [TopologicalSpace S] [TopologicalSpace Q] (P : S→Q)
    (e e' : OpenPartialHomeomorph Q SpaceModel) (x : S)
    (X : P x∈e.source∩e'.source) :
    (fun y : SpaceModel=>e' (e.symm y)) (e (P x))=e' (P x) := by
  change e' (e.symm (e (P x)))=e' (P x)
  rw [e.left_inv X.1]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOriginalProjection_true_target_chart_compact_support_lifts_to_same_source
#print axioms EMClassification.Tod4.actualOriginalProjection_true_chart_composition_has_same_point_on_target_overlap
