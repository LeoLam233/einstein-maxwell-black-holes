import TOD6_OTHER_END_ACTUAL_SELECTED_CLOSED_TAIL_AMBIENT_R3
import Mathlib.Analysis.Normed.Module.FiniteDimension
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The actual selected original labels escape every compact set of
the original ambient M. This is stronger than relative closedness in
D∞ and is the fitting input for the original finite-ended cover. -/
theorem ClassificationInput.other_end_actual_selected_escaping_labels_avoid_every_ambient_compact
    (H : ClassificationInput (M:=M) (S:=S)) (K : Set M) (hK : IsCompact K) :
    ∃ R > H.R, ∀ x : SpaceModel, R < ‖x‖ → H.selectedEnd.ι x ∉ K := by
  obtain ⟨r,hr,hA⟩ := H.other_end_actual_selected_closed_tail_is_closed_in_ambient
  let A := H.selectedEnd.ι '' {x : SpaceModel | r ≤ ‖x‖}
  let F := {x : SpaceModel // H.selectedEnd.R₀ < ‖x‖}
  let J : F → M := fun x => H.selectedEnd.ι x.val
  let D : Set F := {x | r ≤ ‖x.val‖ ∧ J x ∈ K}
  have hEq : J '' D = K ∩ A := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx.2,x.val,hx.1,rfl⟩
    · rintro ⟨hp,x,hx,rfl⟩
      exact ⟨⟨x,H.beyond_original_radius.trans_le (hr.le.trans hx)⟩,⟨hx,hp⟩,rfl⟩
  have hD : IsCompact D := H.selectedEnd.embedded.isCompact_iff.mpr (hEq.symm ▸
    hK.inter_right (hA r le_rfl))
  let Q := (Subtype.val : F → SpaceModel) '' D
  have hQ : IsCompact Q := hD.image continuous_subtype_val
  by_cases hN : Q.Nonempty
  · obtain ⟨w,hw,hMax⟩ := hQ.exists_isMaxOn hN continuous_norm.continuousOn
    refine ⟨max r ‖w‖,hr.trans_le (le_max_left _ _),?_⟩
    intro x hx hp
    have hxr : r < ‖x‖ := (le_max_left _ _).trans_lt hx
    have hxQ : x ∈ Q :=
      ⟨⟨x,H.beyond_original_radius.trans (hr.trans hxr)⟩,⟨hxr.le,hp⟩,rfl⟩
    have hBound : ‖x‖ ≤ ‖w‖ := hMax hxQ
    exact (not_lt_of_ge hBound) ((le_max_right _ _).trans_lt hx)
  · refine ⟨r,hr,?_⟩
    intro x hx hp
    exact hN ⟨x,⟨x,H.beyond_original_radius.trans (hr.trans hx)⟩,⟨hx.le,hp⟩,rfl⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_selected_escaping_labels_avoid_every_ambient_compact


