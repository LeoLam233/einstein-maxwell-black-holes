import TOD6_OTHER_END_ACTUAL_ARBITRARY_MARKING_CLOSED_TAIL_R2
import TOD6_OTHER_END_ACTUAL_DOUBLE_ARRIVAL_COMPACT
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput

/-- A closed original cut component, truncated at the original radial
coordinate of any marked end, meets the actual compact causal diamond
in a compact set of original Cartesian labels. -/
theorem other_end_actual_marked_cut_double_arrival_labels_compact
    (H : ClassificationInput (M:=M) (S:=S))
    (x : SpaceModel) (hx : H.R < ‖x‖) (B : Set H.outside)
    (hB : IsCompact B) (hne : B.Nonempty) (hTail : ∀ q ∈ B, q.val ∈ endTail H.selectedEnd.ι H.R)
    (A : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (S₀ : Set H.outside) (hS₀ : IsClosed S₀) :
    ∃ R₁ > A.R₀, ∀ r ≥ R₁, ∀ t : ℝ, IsCompact
      {u : SpaceModel | r ≤ ‖u‖ ∧ ∃ p ∈ S₀, p.val = A.ι u ∧
        H.otherEndActualForwardArrival B p ≤ t ∧ H.otherEndActualBackwardArrival B p ≤ t} := by
  obtain ⟨R₁,hR₁,hT⟩ := H.other_end_actual_arbitrary_marking_far_tails_are_closed A
  refine ⟨R₁,hR₁,fun r hr t => ?_⟩
  let C := A.cutChart '' {u : SpaceModel | r ≤ ‖u‖}
  let N := {p : H.outside | H.otherEndActualForwardArrival B p ≤ t ∧ H.otherEndActualBackwardArrival B p ≤ t}
  let K := (N ∩ S₀) ∩ ((Subtype.val : H.outside → M) ⁻¹' (H.cut.inclusion '' C))
  have hK : IsCompact K := ((H.other_end_actual_double_arrival_window_compact x hx B hB hne hTail t).inter_right
    hS₀).inter_right (H.actualCutClosedImage_closedInOutside C (hT r hr))
  let F := {u : SpaceModel // A.R₀ < ‖u‖}
  let D : Set F := {u | r ≤ ‖u.val‖ ∧ ∃ p ∈ N ∩ S₀, p.val = A.ι u.val}
  let J : F → M := fun u => A.ι u.val
  have hEq : J '' D = Subtype.val '' K := by
    ext q
    constructor
    · rintro ⟨u,⟨hu,p,hp,hEq⟩,rfl⟩
      exact ⟨p,⟨hp,A.cutChart u.val,⟨u.val,hu,rfl⟩,
        (A.sameCut u.property).symm.trans hEq.symm⟩,hEq⟩
    · rintro ⟨p,⟨hp,y,⟨u,hu,hY⟩,hP⟩,rfl⟩
      have hU : A.R₀ < ‖u‖ := hR₁.trans_le (hr.trans hu)
      have hq : A.ι u = p.val := (A.sameCut hU).trans
        ((congrArg H.cut.inclusion hY).trans hP)
      exact ⟨⟨u,hU⟩,⟨hu,p,hp,hq.symm⟩,hq⟩
  have hI : Topology.IsEmbedding J := A.embedded
  have hD : IsCompact D := hI.isCompact_iff.mpr (hEq.symm ▸ hK.image continuous_subtype_val)
  have hD' : (Subtype.val : F → SpaceModel) '' D =
      {u : SpaceModel | r ≤ ‖u‖ ∧ ∃ p ∈ S₀, p.val = A.ι u ∧
        H.otherEndActualForwardArrival B p ≤ t ∧ H.otherEndActualBackwardArrival B p ≤ t} := by
    ext u
    constructor
    · rintro ⟨v,⟨hv,p,hp,he⟩,rfl⟩
      exact ⟨hv,p,hp.2,he,hp.1.1,hp.1.2⟩
    · rintro ⟨hu,p,hp,he,hf,hb⟩
      exact ⟨⟨u,hR₁.trans_le (hr.trans hu)⟩,⟨hu,p,⟨⟨hf,hb⟩,hp⟩,he⟩,rfl⟩
  rw [←hD']
  exact hD.image continuous_subtype_val

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_marked_cut_double_arrival_labels_compact

