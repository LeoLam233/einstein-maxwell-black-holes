import DOC_ACTUAL_PROPER_FREE_ACTION_R2

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
noncomputable section
variable (H : ClassificationInput (M:=M) (S:=S))

theorem actualStationary_compact_hit_times (p : H.outside)
    (K : Set H.outside) (hK : IsCompact K) :
    ∃ R : ℝ, ∀ t : ℝ, (H.actualOrbitActionMap (t,p)).2 ∈ K → |t| ≤ R := by
  let C : Set (H.outside × H.outside) := {p} ×ˢ K
  have hC : IsCompact C := isCompact_singleton.prod hK
  have hPre := H.actualOrbitActionMap_proper.isCompact_preimage hC
  have hP := (hPre.image continuous_fst).image continuous_abs
  obtain ⟨R,hR⟩ := hP.bddAbove
  refine ⟨R,fun t ht => hR ⟨t,⟨(t,p),?_,rfl⟩,rfl⟩⟩
  exact ⟨rfl,ht⟩

theorem stationary_no_late_compact_hits (p : H.outside) (K : Set H.outside) (hK : IsCompact K)
    {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atTop) :
    ¬ (∀ᶠ n in atTop, (H.actualOrbitActionMap (τ n,p)).2 ∈ K) := by
  intro hf
  obtain ⟨R,hR⟩ := H.actualStationary_compact_hit_times p K hK
  have hlate : ∀ᶠ n in atTop, R+1 ≤ τ n := (tendsto_atTop.1 hτ) (R+1)
  obtain ⟨n,hn,hn'⟩ := (hf.and hlate).exists
  have hbound := (le_abs_self (τ n)).trans (hR (τ n) hn)
  linarith only [hbound,hn']

end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.actualStationary_compact_hit_times
#print axioms EMClassification.ClassificationInput.stationary_no_late_compact_hits
