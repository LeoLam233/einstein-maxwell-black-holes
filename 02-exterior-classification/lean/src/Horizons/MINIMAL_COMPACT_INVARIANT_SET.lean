import TOD6_HORIZON_MINIMAL_INVARIANT_HALF_DENSE
import Mathlib.Order.Zorn

open Set Function
namespace EMClassification
variable {M : Type*} [TopologicalSpace M] [T2Space M]

theorem horizon_compact_invariant_has_minimal
    (φ : StationaryFlow M) (K : Set M) (hK : IsCompact K) (hne : K.Nonempty)
    (hInv : ∀ t, MapsTo (φ.eval t) K K) :
    ∃ A : Set M, IsCompact A ∧ A.Nonempty ∧ A ⊆ K ∧
      (∀ t, MapsTo (φ.eval t) A A) ∧
      ∀ B : Set M, IsCompact B → B.Nonempty → B ⊆ A →
        (∀ t, MapsTo (φ.eval t) B B) → B = A := by
  let S : Set (Set M) := {A | IsCompact A ∧ A.Nonempty ∧ A ⊆ K ∧
    ∀ t, MapsTo (φ.eval t) A A}
  have hKS : K ∈ S := ⟨hK,hne,Subset.rfl,hInv⟩
  have hChain (c : Set (Set M)) (hcs : c ⊆ S) (hc : IsChain (· ⊆ ·) c)
      (hnc : c.Nonempty) :
      ∃ L ∈ S, ∀ A ∈ c, L ⊆ A := by
    let f : c → Set M := fun i => i.val
    let L := ⋂ i : c, f i
    obtain ⟨z,hz⟩ := hnc
    let _ : Nonempty c := ⟨⟨z,hz⟩⟩
    have hD : Directed (· ⊇ ·) f := by
      intro i j
      rcases hc.total i.2 j.2 with hij | hji
      · exact ⟨i,Subset.rfl,hij⟩
      · exact ⟨j,hji,Subset.rfl⟩
    have hA (i : c) : i.val ∈ S := hcs i.2
    have hCn (i : c) : (f i).Nonempty := (hA i).2.1
    have hC (i : c) : IsCompact (f i) := (hA i).1
    have hCl (i : c) : IsClosed (f i) := (hC i).isClosed
    have hN : L.Nonempty := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      f hD hCn hC hCl
    have hSub (i : c) : L ⊆ f i := iInter_subset f i
    have hL : L ⊆ K := (hSub ⟨z,hz⟩).trans (hcs hz).2.2.1
    have hlC : IsCompact L := hK.of_isClosed_subset (isClosed_iInter hCl) hL
    have hlI (t : ℝ) : MapsTo (φ.eval t) L L := by
      intro y hy
      exact mem_iInter.mpr (fun i => (hA i).2.2.2 t (mem_iInter.mp hy i))
    exact ⟨L,⟨hlC,hN,hL,hlI⟩,fun A hA' => hSub ⟨A,hA'⟩⟩
  obtain ⟨A,_,hA⟩ := zorn_superset_nonempty S hChain K hKS
  have hp : A ∈ S := hA.1
  refine ⟨A,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,?_⟩
  intro B hB hb hsub hi
  have hbS : B ∈ S := ⟨hB,hb,hsub.trans hp.2.2.1,hi⟩
  exact Subset.antisymm hsub (hA.2 hbS hsub)

end EMClassification
#print axioms EMClassification.horizon_compact_invariant_has_minimal