import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.ContinuousOn

open Set
namespace EMClassification

/-- Actual covering sheets separate distinct points over the same base
point. Points over different base points are separated by preimages of
disjoint base neighborhoods. No global countability is involved. -/
theorem actualCover_t2_of_sheetFamilies
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    (p : Y → X) (hp : Continuous p) (U : X → Set X)
    (hcenter : ∀ x, x ∈ U x) (I : X → Type*) (W : ∀ x : X, I x → Set Y)
    (hW : ∀ x i, IsOpen (W x i))
    (hd : ∀ x, Pairwise fun i j => Disjoint (W x i) (W x j))
    (hi : ∀ x i, InjOn p (W x i))
    (hcover : ∀ x, p ⁻¹' U x ⊆ ⋃ i, W x i) :
    T2Space Y where
  t2 := by
    intro a b hab
    by_cases he : p a = p b
    · have ha : a ∈ p ⁻¹' U (p a) := hcenter (p a)
      have hb : b ∈ p ⁻¹' U (p a) := by
        change p b ∈ U (p a)
        rw [← he]
        exact hcenter (p a)
      obtain ⟨i,ha'⟩ := mem_iUnion.mp (hcover (p a) ha)
      obtain ⟨j,hb'⟩ := mem_iUnion.mp (hcover (p a) hb)
      have hij : i ≠ j := by
        intro h
        subst j
        exact hab (hi (p a) i ha' hb' he)
      exact ⟨W (p a) i,W (p a) j,hW _ _,hW _ _,ha',hb',hd (p a) hij⟩
    · obtain ⟨A,B,hA,hB,ha,hb,hsep⟩ := t2_separation he
      refine ⟨p ⁻¹' A,p ⁻¹' B,hA.preimage hp,hB.preimage hp,ha,hb,?_⟩
      apply Set.disjoint_left.mpr
      intro z hzA hzB
      exact Set.disjoint_left.mp hsep hzA hzB

end EMClassification

#print axioms EMClassification.actualCover_t2_of_sheetFamilies
