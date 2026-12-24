import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Change the radial marking on the same genuine numbered collar without
identifying the two written radii. Connected deeply entering products cannot
visit a second component of an actual complementary end cover. A genuine
arbitrarily deep same-label meeting selects which open component is theirs. -/
namespace EMClassification.Tod3.Recovery
open Set Function
open scoped Topology

def actualCommonLabelProductTail {Q Ω : Type*} (X : ℝ × Ω → Q) (s : ℝ) : Set Q :=
  X '' (Ioi s ×ˢ (univ : Set Ω))

/-- No regularity, injectivity or equality is assumed between the written
radial clocks. This conclusion is the actual cofinal pointwise relation
needed to transfer the same physical developed point and lapse estimate. -/
theorem kn_actual_arbitrarily_deep_meetings_of_the_same_original_label_force_each_later_connected_true_product_wholly_into_that_labels_material_reference
    {Q I Ω : Type*} [TopologicalSpace Q] (Ξ : I → Type*)
    (X : I → ℝ × Ω → Q) (J : ∀ i,ℝ × Ξ i → Q)
    (x₀ j₀ : I → ℝ) (outer : ℕ → Set Q)
    (conn : ∀ i b,x₀ i ≤ b → IsPreconnected (actualCommonLabelProductTail (X i) b))
    (escape : ∀ (i : I) (C : Set Q),IsCompact C → ∃ b ≥ x₀ i,Disjoint (actualCommonLabelProductTail (X i) b) C)
    (materialOpen : ∀ i (n : ℕ),IsOpen (actualCommonLabelProductTail (J i) (j₀ i + (n : ℝ))))
    (farOpen : ∀ n,IsOpen (outer n))
    (sep : ∀ i j,i ≠ j → ∀ (n : ℕ),Disjoint
      (actualCommonLabelProductTail (J i) (j₀ i + (n : ℝ)))
      (actualCommonLabelProductTail (J j) (j₀ j + (n : ℝ))))
    (farSep : ∀ i (n : ℕ),Disjoint (actualCommonLabelProductTail (J i) (j₀ i + (n : ℝ))) (outer n))
    (core : ∀ n : ℕ,IsCompact ((⋃ i,actualCommonLabelProductTail (J i) (j₀ i + (n : ℝ))) ∪ outer n)ᶜ)
    (sameLabel : ∀ i b (n : ℕ),x₀ i ≤ b →
      (actualCommonLabelProductTail (X i) b ∩
        actualCommonLabelProductTail (J i) (j₀ i + (n : ℝ))).Nonempty) :
    ∀ i a,∃ b,∀ t ≥ b,∀ angle,∃ s ≥ a,∃ y : Ξ i,X i (t,angle)=J i (s,y) := by
  classical
  intro i a
  obtain ⟨n,hn⟩ := exists_nat_ge (a-j₀ i)
  let region := fun j => actualCommonLabelProductTail (J j) (j₀ j + (n : ℝ))
  let other := outer n ∪ ⋃ j : {j : I // j ≠ i},region j.val
  let C := ((⋃ j,region j) ∪ outer n)ᶜ
  obtain ⟨b,hb,away⟩ := escape i C (core n)
  let S := actualCommonLabelProductTail (X i) b
  have otherOpen : IsOpen other :=
    (farOpen n).union (isOpen_iUnion (fun j => materialOpen j.val n))
  have dis : Disjoint (region i) other := by
    rw [Set.disjoint_left]
    intro p here rest
    rcases rest with last | h
    · exact Set.disjoint_left.mp (farSep i n) here last
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
      exact Set.disjoint_left.mp (sep i j.val (Ne.symm j.property) n) here hj
  have covers : S ⊆ region i ∪ other := by
    intro q hq
    have hcover : q ∈ (⋃ j,region j) ∪ outer n :=
      not_not.mp (fun nmem => Set.disjoint_left.mp away hq nmem)
    rcases hcover with hm | hf
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hm
      by_cases eq : j=i
      · exact Or.inl (eq ▸ hj)
      · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨⟨j,eq⟩,hj⟩))
    · exact Or.inr (Or.inl hf)
  have all : S ⊆ region i :=
    (conn i b hb).subset_left_of_subset_union (materialOpen i n) otherOpen dis covers (sameLabel i b n hb)
  refine ⟨b+1,fun t ht angle => ?_⟩
  have bt : b<t := (lt_add_of_pos_right b zero_lt_one).trans_le ht
  have q : X i (t,angle) ∈ S := ⟨(t,angle),⟨bt,Set.mem_univ _⟩,rfl⟩
  obtain ⟨⟨s,y⟩,hs,eq⟩ := all q
  have hz : j₀ i + (n : ℝ) < s := hs.1
  have ha : a ≤ j₀ i + (n : ℝ) := by
    calc
      a = (a-j₀ i)+j₀ i := (sub_add_cancel _ _).symm
      _ ≤ (n : ℝ)+j₀ i := add_le_add hn (le_refl (j₀ i))
      _ = j₀ i+(n : ℝ) := add_comm _ _
  exact ⟨s,ha.trans hz.le,y,eq.symm⟩

#print axioms kn_actual_arbitrarily_deep_meetings_of_the_same_original_label_force_each_later_connected_true_product_wholly_into_that_labels_material_reference
end EMClassification.Tod3.Recovery
