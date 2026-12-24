import TOD6_HORIZON_MINIMAL_INVARIANT_VISIBILITY
import TOD6_HORIZON_GENERATOR_ACTUAL_AMBIENT_PUSHUP
import DOC_SET_GEOMETRY_R2

open Set Function Filter
open scoped Topology Manifold
namespace EMClassification
variable {M Y S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace Y] [T2Space Y] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Properly named phase projection: the visible part of an invariant
minimal set is all of it once an actual causal orbit has any visible
point. No assumption that phase projection is injective is used. -/
theorem ClassificationInput.actual_minimal_causal_orbits_future_visible_all
    (H : ClassificationInput (M:=M) (S:=S))
    (φ : StationaryFlow Y) (P : Y → M) (hP : Continuous P)
    (hCont : ∀ s, Continuous (φ.eval s))
    (K : Set Y) (hK : IsCompact K) (hInv : ∀ s, MapsTo (φ.eval s) K K)
    (hMin : ∀ L : Set Y, IsCompact L → L.Nonempty → L ⊆ K →
      (∀ s, MapsTo (φ.eval s) L L) → L = K)
    (hMeet : (K ∩ P ⁻¹' chronoFuture H.g H.timeDirection H.saturatedEnd).Nonempty)
    (hCausal : ∀ t ≥ (0:ℝ), ∀ x ∈ K, CausalReach H.g H.timeDirection (P x) (P (φ.eval t x))) :
    K ⊆ P ⁻¹' chronoFuture H.g H.timeDirection H.saturatedEnd := by
  let V := chronoFuture H.g H.timeDirection H.saturatedEnd
  have hOpen : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨z,hz,hzy⟩
    exact mem_of_superset ((chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz
      H.timeDirection H.direction_continuous H.timelike_direction z).mem_nhds hzy)
      (fun y' hy' => ⟨z,hz,hy'⟩)
  apply horizon_minimal_invariant_open_visibility_all φ hCont K hK hInv hMin
    (P ⁻¹' V) (hOpen.preimage hP) hMeet
  intro t ht x hx
  rcases hx.2 with ⟨p,hp,hh⟩
  exact ⟨p,hp,(actual_ambient_causal_absorbs_strict H.g H.g_smooth H.lorentz
    H.timeDirection H.direction_continuous H.timelike_direction (hCausal t ht x hx.1)).1 _ hh⟩

end EMClassification
#print axioms EMClassification.ClassificationInput.actual_minimal_causal_orbits_future_visible_all