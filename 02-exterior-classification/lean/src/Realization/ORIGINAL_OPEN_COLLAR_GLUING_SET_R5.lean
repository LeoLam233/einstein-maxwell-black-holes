import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Tactic

/-! The manifold obtained by attaching collars has one canonical
representative for every actual exterior point. All points on or beyond
a root retain their collar tag. No point in the exterior gets removed,
and distinct inner ends are never accidentally identified. -/
namespace EMClassification.ConverseGlue
open Set Function
noncomputable section
set_option autoImplicit false
variable {X I : Type*} {C:I→Type*} [TopologicalSpace X]
variable [∀i,TopologicalSpace (C i)]

def Space (e : ∀i, OpenPartialHomeomorph (C i) X) :=
  X ⊕ (Σ i, {c:C i // c∉(e i).source})

def exteriorIncl (e : ∀i, OpenPartialHomeomorph (C i) X) (x:X) : Space e :=
  Sum.inl x

def collarIncl (e : ∀i, OpenPartialHomeomorph (C i) X) (i:I) (c:C i) : Space e := by
  classical
  exact if h:c∈(e i).source then Sum.inl (e i c) else Sum.inr ⟨i,⟨c,h⟩⟩

def producer (e : ∀i, OpenPartialHomeomorph (C i) X) : X ⊕ (Σ i,C i) → Space e :=
  Sum.elim (exteriorIncl e) (fun s=>collarIncl e s.1 s.2)

theorem exteriorIncl_injective (e : ∀i, OpenPartialHomeomorph (C i) X) :
    Injective (exteriorIncl e) := fun _ _ h=>Sum.inl.inj h

theorem producer_surjective (e : ∀i, OpenPartialHomeomorph (C i) X) :
    Surjective (producer e) := by
  rintro (x|⟨i,⟨c,hc⟩⟩)
  · exact ⟨Sum.inl x,rfl⟩
  · refine ⟨Sum.inr ⟨i,c⟩,?_⟩
    change collarIncl e i c=_
    simp [collarIncl,hc]
    rfl

theorem collarIncl_agrees (e : ∀i, OpenPartialHomeomorph (C i) X)
    (i:I) (c:C i) (hc:c∈(e i).source) : collarIncl e i c=exteriorIncl e (e i c) := by
  simp [collarIncl,hc,exteriorIncl]
  rfl

theorem collarIncl_beyond (e : ∀i, OpenPartialHomeomorph (C i) X)
    (i:I) (c:C i) (hc:c∉(e i).source) : collarIncl e i c=Sum.inr ⟨i,⟨c,hc⟩⟩ := by
  simp [collarIncl,hc]
  rfl

theorem collarIncl_injective (e : ∀i, OpenPartialHomeomorph (C i) X) (i:I) :
    Injective (collarIncl e i) := by
  intro a b eq
  by_cases ha:a∈(e i).source <;> by_cases hb:b∈(e i).source
  · rw [collarIncl_agrees e i a ha,collarIncl_agrees e i b hb] at eq
    exact (e i).injOn ha hb (exteriorIncl_injective e eq)
  · rw [collarIncl_agrees e i a ha,collarIncl_beyond e i b hb] at eq
    simp [exteriorIncl] at eq
  · rw [collarIncl_beyond e i a ha,collarIncl_agrees e i b hb] at eq
    simp [exteriorIncl] at eq
  · rw [collarIncl_beyond e i a ha,collarIncl_beyond e i b hb] at eq
    have q := (Sigma.mk.inj_iff.mp (Sum.inr.inj eq)).2
    exact congrArg Subtype.val (eq_of_heq q)

theorem exterior_preimage_collar (e : ∀i, OpenPartialHomeomorph (C i) X)
    (i:I) (V:Set (C i)) :
    exteriorIncl e ⁻¹' (collarIncl e i '' V) = e i '' ((e i).source ∩ V) := by
  ext x
  constructor
  · rintro ⟨c,hV,eq⟩
    by_cases hs:c∈(e i).source
    · rw [collarIncl_agrees e i c hs] at eq
      exact ⟨c,⟨hs,hV⟩,exteriorIncl_injective e eq⟩
    · rw [collarIncl_beyond e i c hs] at eq
      simp [exteriorIncl] at eq
  · rintro ⟨c,⟨hs,hV⟩,rfl⟩
    exact ⟨c,hV,collarIncl_agrees e i c hs⟩

theorem collar_preimage_exterior (e : ∀i, OpenPartialHomeomorph (C i) X)
    (i:I) (V:Set X) :
    collarIncl e i ⁻¹' (exteriorIncl e '' V) = (e i).source ∩ (e i) ⁻¹' V := by
  ext c
  constructor
  · rintro ⟨x,hV,eq⟩
    by_cases hs:c∈(e i).source
    · rw [collarIncl_agrees e i c hs] at eq
      refine ⟨hs,?_⟩
      change e i c∈V
      rwa [←exteriorIncl_injective e eq]
    · rw [collarIncl_beyond e i c hs] at eq
      simp [exteriorIncl] at eq
  · rintro ⟨hs,hV⟩
    exact ⟨e i c,hV,(collarIncl_agrees e i c hs).symm⟩

theorem collar_preimage_other_collar (e : ∀i, OpenPartialHomeomorph (C i) X)
    (i j:I) (ij:i≠j) (V:Set (C j)) :
    collarIncl e i ⁻¹' (collarIncl e j '' V) =
      (e i).source ∩ (e i) ⁻¹' (e j '' ((e j).source ∩ V)) := by
  ext a
  constructor
  · rintro ⟨b,hV,eq⟩
    by_cases ha:a∈(e i).source <;> by_cases hb:b∈(e j).source
    · rw [collarIncl_agrees e i a ha,collarIncl_agrees e j b hb] at eq
      exact ⟨ha,b,⟨hb,hV⟩,exteriorIncl_injective e eq⟩
    · rw [collarIncl_agrees e i a ha,collarIncl_beyond e j b hb] at eq
      simp [exteriorIncl] at eq
    · rw [collarIncl_beyond e i a ha,collarIncl_agrees e j b hb] at eq
      simp [exteriorIncl] at eq
    · rw [collarIncl_beyond e i a ha,collarIncl_beyond e j b hb] at eq
      exact (ij (congrArg Sigma.fst (Sum.inr.inj eq)).symm).elim
  · rintro ⟨ha,b,⟨hb,hV⟩,eq⟩
    refine ⟨b,hV,?_⟩
    rw [collarIncl_agrees e i a ha,collarIncl_agrees e j b hb,eq]

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.producer_surjective
#print axioms EMClassification.ConverseGlue.collarIncl_injective
#print axioms EMClassification.ConverseGlue.exterior_preimage_collar
#print axioms EMClassification.ConverseGlue.collar_preimage_exterior
#print axioms EMClassification.ConverseGlue.collar_preimage_other_collar
