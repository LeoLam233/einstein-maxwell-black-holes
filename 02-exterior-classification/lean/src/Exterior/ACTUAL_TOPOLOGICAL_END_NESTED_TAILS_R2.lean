import INPUT_FOUNDATION

open Set
namespace EMClassification

/-- A nested family of nonempty connected tails that escapes every compact
set determines an end in the original inverse system of compact complements. -/
theorem actualTopologicalEnd_of_nestedTails {X : Type*} [TopologicalSpace X]
    (F : ℝ → Set X) (hdec : Antitone F)
    (hne : ∀ R, (F R).Nonempty) (hconn : ∀ R, IsPreconnected (F R))
    (havoid : ∀ K : {K : Set X // IsCompact K}, ∃ R, F R ⊆ K.valᶜ) :
    ∃ e : TopologicalEnd X, ∀ K, ∃ R, F R ⊆ e.side K := by
  classical
  let r (K : {K : Set X // IsCompact K}) : ℝ := (havoid K).choose
  have hr (K) : F (r K) ⊆ K.valᶜ := (havoid K).choose_spec
  let a (K : {K : Set X // IsCompact K}) : X := (hne (r K)).choose
  have ha (K) : a K ∈ F (r K) := (hne (r K)).choose_spec
  let side (K : {K : Set X // IsCompact K}) : Set X :=
    connectedComponentIn K.valᶜ (a K)
  have hside (K) : F (r K) ⊆ side K :=
    (hconn (r K)).subset_connectedComponentIn (ha K) (hr K)
  refine ⟨⟨side,?_,?_⟩,?_⟩
  · intro K
    exact ⟨a K,hr K (ha K),rfl⟩
  · intro K L hKL
    obtain ⟨y,hy⟩ := hne (max (r K) (r L))
    have hyK : y ∈ side K := hside K (hdec (le_max_left _ _) hy)
    have hyL : y ∈ side L := hside L (hdec (le_max_right _ _) hy)
    have hSK : side K ⊆ K.valᶜ := connectedComponentIn_subset _ _
    have hSL : side L ⊆ K.valᶜ := by
      intro z hz hzK
      exact (connectedComponentIn_subset _ _ hz) (hKL hzK)
    have h1 : side K ⊆ connectedComponentIn K.valᶜ y :=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn hyK hSK
    have h2 : connectedComponentIn K.valᶜ y ⊆ side K :=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (h1 (mem_connectedComponentIn (hr K (ha K)))) (connectedComponentIn_subset _ _)
    exact (isPreconnected_connectedComponentIn.subset_connectedComponentIn hyL hSL).trans h2
  · intro K
    exact ⟨r K,hside K⟩

end EMClassification

#print axioms EMClassification.actualTopologicalEnd_of_nestedTails
