import TOD6_HORIZON_GENERATOR_ACTUAL_SECTION_RELATIVELY_CLOSED

open Set Function
open scoped Manifold
namespace EMClassification
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- A compact box strictly inside the actual exterior tube carries a
compact preimage of the same original slice component. This is the
compactness used to continue the infinite-affine-branch slice orbit
on every fixed finite affine time interval. -/
theorem ClassificationInput.actual_tube_compact_slice_preimage
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.cutInExterior)
    (K : Set X) (hK : IsCompact K)
    (Ψ : X → M) (hΨ : ContinuousOn Ψ K) (hIn : MapsTo Ψ K H.outside) :
    IsCompact {y | y ∈ K ∧ Ψ y ∈ Subtype.val '' H.actualExteriorSectionComponent x} := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ψ : K → H.outside := fun y => ⟨Ψ y,hIn y.2⟩
  have hψ : Continuous ψ := by
    exact (continuousOn_iff_continuous_domRestrict.mp hΨ).subtype_mk _
  let A := ψ ⁻¹' H.actualExteriorSectionComponent x
  have hA : IsClosed A := H.original_tube_section_preimage_isClosed x ψ hψ
  have hC : IsCompact (Subtype.val '' A) := hA.isCompact.image continuous_subtype_val
  have hEq : Subtype.val '' A =
      {y | y ∈ K ∧ Ψ y ∈ Subtype.val '' H.actualExteriorSectionComponent x} := by
    ext y
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.2,⟨ψ u,hu,rfl⟩⟩
    · rintro ⟨hy,⟨v,hv,he⟩⟩
      refine ⟨⟨y,hy⟩,?_,rfl⟩
      have h : v = ψ ⟨y,hy⟩ := Subtype.ext he
      change ψ ⟨y,hy⟩ ∈ H.actualExteriorSectionComponent x
      rwa [← h]
  rwa [hEq] at hC

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_tube_compact_slice_preimage