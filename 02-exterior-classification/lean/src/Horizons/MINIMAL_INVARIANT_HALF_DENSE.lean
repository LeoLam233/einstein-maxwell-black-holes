import TOD6_HORIZON_COMPACT_POSITIVE_ORBIT_TAIL_R2

open Set Function
namespace EMClassification
variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- On a minimal compact invariant set, the tail limit of every positive
half-orbit is the whole set, so crossings of relative open pieces occur
arbitrarily late. -/
theorem horizon_minimal_invariant_positive_half_dense
    (φ : StationaryFlow M) (hCont : ∀ s, Continuous (φ.eval s))
    (K : Set M) (hK : IsCompact K) (hInv : ∀ s, MapsTo (φ.eval s) K K)
    (hMin : ∀ L : Set M, IsCompact L → L.Nonempty → L ⊆ K →
      (∀ s, MapsTo (φ.eval s) L L) → L = K)
    {x : M} (hx : x ∈ K) (a : ℝ) :
    closure ((fun t => φ.eval t x) '' Ici a) = K := by
  obtain ⟨hNE,hC,hSub⟩ := horizon_positive_orbit_tail_nonempty_compact φ x K hK
    (fun t _ => hInv t hx)
  have hEq := hMin _ hC hNE hSub (horizon_positive_orbit_tail_invariant φ x hCont)
  refine Subset.antisymm (closure_minimal ?_ hK.isClosed) ?_
  · rintro _ ⟨t,_,rfl⟩
    exact hInv t hx
  · intro y hy
    have hy' : y ∈ horizonPositiveOrbitTail φ x := by rwa [hEq]
    exact mem_iInter.mp hy' a

end EMClassification
#print axioms EMClassification.horizon_minimal_invariant_positive_half_dense