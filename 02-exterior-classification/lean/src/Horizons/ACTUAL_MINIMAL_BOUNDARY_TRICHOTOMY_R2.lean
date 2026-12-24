import TOD6_HORIZON_ACTUAL_MINIMAL_FUTURE_VISIBILITY
import TOD6_HORIZON_ACTUAL_MINIMAL_PAST_VISIBILITY

open Set Function Filter
open scoped Topology Manifold
namespace EMClassification
variable {M Y S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace Y] [T2Space Y] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Actual boundary visibility splits one minimal original causal
limit into a single ordinary sheet or their closed intersection. -/
theorem ClassificationInput.actual_minimal_boundary_horizon_trichotomy
    (H : ClassificationInput (M:=M) (S:=S))
    (φ : StationaryFlow Y) (P : Y → M) (hP : Continuous P)
    (hCont : ∀ s, Continuous (φ.eval s))
    (K : Set Y) (hK : IsCompact K) (hInv : ∀ s, MapsTo (φ.eval s) K K)
    (hMin : ∀ L : Set Y, IsCompact L → L.Nonempty → L ⊆ K →
      (∀ s, MapsTo (φ.eval s) L L) → L = K)
    (hBase : MapsTo P K (closure H.outside \ H.outside))
    (hCausal : ∀ t ≥ (0:ℝ), ∀ x ∈ K, CausalReach H.g H.timeDirection (P x) (P (φ.eval t x))) :
    MapsTo P K H.Hplus ∨ MapsTo P K H.Hminus ∨
      MapsTo P K (H.HplusClosed ∩ H.HminusClosed) := by
  let F := chronoFuture H.g H.timeDirection H.saturatedEnd
  let B := chronoPast H.g H.timeDirection H.saturatedEnd
  have hFB : H.outside = B ∩ F := rfl
  have hCl (x : Y) (hx : x ∈ K) : P x ∈ closure B ∧ P x ∈ closure F := by
    have hb := (hBase hx).1
    rw [hFB] at hb
    exact ⟨closure_mono inter_subset_left hb,closure_mono inter_subset_right hb⟩
  by_cases hf : (K ∩ P ⁻¹' F).Nonempty
  · left
    have hAll := H.actual_minimal_causal_orbits_future_visible_all φ P hP hCont K hK hInv hMin hf hCausal
    intro x hx
    have he : P x ∉ B := fun hb => (hBase hx).2 (hFB.symm ▸ ⟨hb,hAll hx⟩)
    exact ⟨⟨(hCl x hx).1,fun h => he (interior_subset h)⟩,hAll hx⟩
  by_cases hb : (K ∩ P ⁻¹' B).Nonempty
  · right
    left
    have hAll := H.actual_minimal_causal_orbits_past_visible_all φ P hP hCont K hK hInv hMin hb hCausal
    intro x hx
    have he : P x ∉ F := fun hf => (hBase hx).2 (hFB.symm ▸ ⟨hAll hx,hf⟩)
    exact ⟨⟨(hCl x hx).2,fun h => he (interior_subset h)⟩,hAll hx⟩
  right
  right
  intro x hx
  exact ⟨⟨(hCl x hx).1,fun h => hb ⟨x,hx,(show P x ∈ B from interior_subset h)⟩⟩,
    ⟨(hCl x hx).2,fun h => hf ⟨x,hx,(show P x ∈ F from interior_subset h)⟩⟩⟩

end EMClassification
#print axioms EMClassification.ClassificationInput.actual_minimal_boundary_horizon_trichotomy
