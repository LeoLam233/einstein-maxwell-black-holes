import TOD6_HORIZON_MINIMAL_INVARIANT_HALF_DENSE
import TOD6_ACTUAL_TIME_REVERSE_CAUSAL_FOUNDATION_R2

open Set Function Filter
open scoped Topology
namespace EMClassification
variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- The manuscript's visibility argument: an open forward-invariant
visibility region meeting the minimal compact projection contains the
whole projection. It uses the negative half-orbit from each point. -/
theorem horizon_minimal_invariant_open_visibility_all
    (φ : StationaryFlow M) (hCont : ∀ s, Continuous (φ.eval s))
    (K : Set M) (hK : IsCompact K) (hInv : ∀ s, MapsTo (φ.eval s) K K)
    (hMin : ∀ L : Set M, IsCompact L → L.Nonempty → L ⊆ K →
      (∀ s, MapsTo (φ.eval s) L L) → L = K)
    (V : Set M) (hV : IsOpen V) (hMeet : (K ∩ V).Nonempty)
    (hForw : ∀ t ≥ (0:ℝ), ∀ x ∈ K ∩ V, φ.eval t x ∈ V) :
    K ⊆ V := by
  let φ' := horizon_actual_stationary_flow_reverse φ
  have hCont' (s : ℝ) : Continuous (φ'.eval s) := hCont (-s)
  have hInv' (s : ℝ) : MapsTo (φ'.eval s) K K := hInv (-s)
  have hMin' (L : Set M) (hC : IsCompact L) (hne : L.Nonempty) (hsub : L ⊆ K)
      (hL : ∀ s, MapsTo (φ'.eval s) L L) : L = K := by
    apply hMin L hC hne hsub
    intro s
    have h := hL (-s)
    change MapsTo (φ.eval (- -s)) L L at h
    rwa [neg_neg] at h
  obtain ⟨p,hpK,hpV⟩ := hMeet
  intro x hx
  have hD := horizon_minimal_invariant_positive_half_dense φ' hCont' K hK hInv' hMin' hx 0
  have hP : p ∈ closure ((fun t => φ'.eval t x) '' Ici (0:ℝ)) := by rwa [hD]
  obtain ⟨y,hyV,hy⟩ := mem_closure_iff_nhds.mp hP V (hV.mem_nhds hpV)
  obtain ⟨t,ht,rfl⟩ := hy
  have hX := hForw t ht _ ⟨hInv' t hx,hyV⟩
  change φ.eval t (φ.eval (-t) x) ∈ V at hX
  rwa [← φ.add,add_neg_cancel,φ.zero] at hX

end EMClassification
#print axioms EMClassification.horizon_minimal_invariant_open_visibility_all