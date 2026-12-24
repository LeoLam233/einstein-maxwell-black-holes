import TOD6_HORIZON_ACTUAL_MINIMAL_FUTURE_VISIBILITY

open Set Function Filter
open scoped Topology Manifold
namespace EMClassification
variable {M Y S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace Y] [T2Space Y] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Past-sheet counterpart of the original minimal-set visibility
argument, using the same flow with reversed parameter. -/
theorem ClassificationInput.actual_minimal_causal_orbits_past_visible_all
    (H : ClassificationInput (M:=M) (S:=S))
    (φ : StationaryFlow Y) (P : Y → M) (hP : Continuous P)
    (hCont : ∀ s, Continuous (φ.eval s))
    (K : Set Y) (hK : IsCompact K) (hInv : ∀ s, MapsTo (φ.eval s) K K)
    (hMin : ∀ L : Set Y, IsCompact L → L.Nonempty → L ⊆ K →
      (∀ s, MapsTo (φ.eval s) L L) → L = K)
    (hMeet : (K ∩ P ⁻¹' chronoPast H.g H.timeDirection H.saturatedEnd).Nonempty)
    (hCausal : ∀ t ≥ (0:ℝ), ∀ x ∈ K, CausalReach H.g H.timeDirection (P x) (P (φ.eval t x))) :
    K ⊆ P ⁻¹' chronoPast H.g H.timeDirection H.saturatedEnd := by
  let ψ : StationaryFlow Y :=
    ⟨(fun s => φ.eval (-s)),by simpa only [neg_zero] using φ.zero,
      (fun r s x => by rw [neg_add,φ.add])⟩
  let W := chronoPast H.g H.timeDirection H.saturatedEnd
  have hOpen : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨p,hp,hyp⟩
    exact mem_of_superset ((chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz
      H.timeDirection H.direction_continuous H.timelike_direction p).mem_nhds hyp)
      (fun y' hy' => ⟨p,hp,hy'⟩)
  have hMin' (L : Set Y) (hLC : IsCompact L) (hLN : L.Nonempty) (hLK : L ⊆ K)
      (hI : ∀ s, MapsTo (ψ.eval s) L L) : L = K :=
    hMin L hLC hLN hLK (fun s => by simpa only [ψ,neg_neg] using hI (-s))
  apply horizon_minimal_invariant_open_visibility_all ψ (fun s => hCont (-s)) K hK
    (fun s => hInv (-s)) hMin' (P ⁻¹' W) (hOpen.preimage hP) hMeet
  intro t ht x hx
  rcases hx.2 with ⟨p,hp,hxp⟩
  have hc := hCausal t ht (φ.eval (-t) x) (hInv (-t) hx.1)
  rw [← φ.add,add_neg_cancel,φ.zero] at hc
  exact ⟨p,hp,(actual_ambient_causal_absorbs_strict H.g H.g_smooth H.lorentz
    H.timeDirection H.direction_continuous H.timelike_direction hc).2 _ hxp⟩

end EMClassification
#print axioms EMClassification.ClassificationInput.actual_minimal_causal_orbits_past_visible_all
