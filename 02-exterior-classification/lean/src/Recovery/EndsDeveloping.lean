import integration_tod3.RecoveryEndsCompactCore
import integration_tod3.RecoveryProperDeveloping
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! C30R L5283–5300. From the real end geometry, first restrict the
actual developing map to the complement of the finite inner limit
values. The same restricted map is proper and has a global inverse
where the source exhibits one exterior fibre. -/
namespace EMClassification.Tod3.Recovery

open Set
open scoped Topology

noncomputable section

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] [T2Space M] [T2Space X]

abbrev EndAvoid {ι : Type*} (P : ι→X) := ((Set.range P)ᶜ : Set X)
abbrev EndRestricted {ι : Type*} (f : M→X) (P : ι→X) := (f ⁻¹' (Set.range P)ᶜ : Set M)

def cutDevelopment {ι : Type*} (f : M→X) (P : ι→X) :
    EndRestricted f P → EndAvoid P := fun x=>⟨f x.val,x.prop⟩

omit [TopologicalSpace M] [TopologicalSpace X] [T2Space M] [T2Space X] in
theorem actual_end_cut_fibre_image {ι : Type*} (f : M→X) (P : ι→X)
    (K : Set (EndAvoid P)) :
    (Subtype.val : EndRestricted f P→M) '' (cutDevelopment f P ⁻¹' K) =
       f ⁻¹' ((Subtype.val : EndAvoid P→X) '' K) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨cutDevelopment f P y,hy,rfl⟩
  · rintro ⟨y,hy,yx⟩
    have xok : f x∉Set.range P := yx ▸ y.prop
    let z : EndRestricted f P := ⟨x,xok⟩
    have hyz : cutDevelopment f P z=y := Subtype.ext yx.symm
    refine ⟨z,?_,rfl⟩
    change cutDevelopment f P z∈K
    rw [hyz]
    exact hy

omit [T2Space M] in
theorem proper_actual_end_cut_development {ι : Type*} [Fintype ι]
    (f : M→X) (hf : Continuous f) (P : ι→X) [LocallyCompactSpace (EndAvoid P)]
    (T : ι→ℕ→Set M) (O : ℕ→Set M)
    (td : ∀ i,Antitone (T i)) (od : Antitone O)
    (core : ∀ n,IsCompact ((⋃ i,T i n) ∪ O n)ᶜ)
    (lim : ∀ i U,U∈𝓝 (P i) → ∃ n,∀ x∈T i n,f x∈U)
    (far : ∀ K : Set X,IsCompact K → ∃ n,∀ x∈O n,f x∉K) :
    IsProperMap (cutDevelopment f P) := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨?_,?_⟩
  · exact (hf.comp continuous_subtype_val).subtype_mk _
  · intro K hK
    let K' : Set X := (Subtype.val : EndAvoid P→X) '' K
    have step : IsCompact K' := hK.image continuous_subtype_val
    have avoid (i : ι) : P i∉K' := by
      rintro ⟨y, hy, h⟩
      exact y.prop ⟨i,h.symm⟩
    have c := compact_preimage_from_finite_end_limits f hf P T O td od core lim far step avoid
    have embedding : Topology.IsEmbedding (Subtype.val : EndRestricted f P→M) := Topology.IsEmbedding.subtypeVal
    apply embedding.isCompact_iff.2
    rw [actual_end_cut_fibre_image]
    exact c

theorem actual_end_cut_development_bijective {ι : Type*} [Fintype ι]
    (f : M→X) (hf : Continuous f) (P : ι→X) [LocallyCompactSpace (EndAvoid P)]
    [PreconnectedSpace (EndAvoid P)] (T : ι→ℕ→Set M) (O : ℕ→Set M)
    (td : ∀ i,Antitone (T i)) (od : Antitone O)
    (core : ∀ n,IsCompact ((⋃ i,T i n) ∪ O n)ᶜ)
    (lim : ∀ i U,U∈𝓝 (P i) → ∃ n,∀ x∈T i n,f x∈U)
    (far : ∀ K : Set X,IsCompact K → ∃ n,∀ x∈O n,f x∉K)
    (loc : IsLocalHomeomorph (cutDevelopment f P)) {x₀ : EndAvoid P}
    (seed : oneActualFibre (cutDevelopment f P) x₀) : Function.Bijective (cutDevelopment f P) :=
  actual_developing_map_bijective (proper_actual_end_cut_development f hf P T O td od core lim far)
    loc seed

#print axioms actual_end_cut_fibre_image
#print axioms proper_actual_end_cut_development
#print axioms actual_end_cut_development_bijective

end
end EMClassification.Tod3.Recovery
