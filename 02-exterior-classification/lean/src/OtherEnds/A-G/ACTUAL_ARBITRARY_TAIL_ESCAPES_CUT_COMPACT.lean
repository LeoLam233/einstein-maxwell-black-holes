import TOD6_OTHER_END_ACTUAL_ARBITRARY_MARKING_CLOSED_TAIL_R2
import Mathlib.Analysis.Normed.Module.FiniteDimension
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- In the original intrinsic cut, every original marked tail has
proper cofinal coordinates. It need not escape compact sets of the
ambient extension: only the selected Killing-timelike end does that
in the stronger theorem. -/
theorem ClassificationInput.other_end_actual_arbitrary_marked_tail_avoids_compact_original_cut
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (K : Set S) (hK : IsCompact K) :
    ∃ R > E.R₀, ∀ x : SpaceModel, R < ‖x‖ → E.cutChart x ∉ K := by
  obtain ⟨r,hr,hA⟩ := H.other_end_actual_arbitrary_marking_far_tails_are_closed E
  let A := E.cutChart '' {x : SpaceModel | r ≤ ‖x‖}
  let F := {x : SpaceModel // E.R₀ < ‖x‖}
  let J : F → M := fun x => E.ι x.val
  let D : Set F := {x | r ≤ ‖x.val‖ ∧ E.cutChart x.val ∈ K}
  have hEq : J '' D = H.cut.inclusion '' (K ∩ A) := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨E.cutChart x.val,⟨hx.2,x.val,hx.1,rfl⟩,(E.sameCut x.property).symm⟩
    · rintro ⟨q,⟨hq,x,hx,he⟩,rfl⟩
      have hX := hr.trans_le hx
      refine ⟨⟨x,hX⟩,⟨hx,he.symm ▸ hq⟩,?_⟩
      exact (E.sameCut hX).trans (congrArg H.cut.inclusion he)
  have hD : IsCompact D := E.embedded.isCompact_iff.mpr
    (hEq.symm ▸ (hK.inter_right (hA r le_rfl)).image H.cut.smooth.continuous)
  let Q := (Subtype.val : F → SpaceModel) '' D
  have hQ : IsCompact Q := hD.image continuous_subtype_val
  by_cases hN : Q.Nonempty
  · obtain ⟨w,hw,hMax⟩ := hQ.exists_isMaxOn hN continuous_norm.continuousOn
    refine ⟨max r ‖w‖,hr.trans_le (le_max_left _ _),?_⟩
    intro x hx hp
    have hxr : r < ‖x‖ := (le_max_left _ _).trans_lt hx
    have hxQ : x ∈ Q := ⟨⟨x,hr.trans hxr⟩,⟨hxr.le,hp⟩,rfl⟩
    have hBound : ‖x‖ ≤ ‖w‖ := hMax hxQ
    exact (not_lt_of_ge hBound) ((le_max_right _ _).trans_lt hx)
  · refine ⟨r,hr,?_⟩
    intro x hx hp
    exact hN ⟨x,⟨x,hr.trans hx⟩,⟨hx.le,hp⟩,rfl⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_arbitrary_marked_tail_avoids_compact_original_cut
