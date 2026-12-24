import DOC_ACTUAL_FAR_ORBIT_TAIL_PATH_CONNECTED

open Set
open scoped Manifold
namespace EMClassification

theorem actualTopologicalEnd_eq_of_commonSides {X : Type*} [TopologicalSpace X]
    (e f : TopologicalEnd X) (h : ∀ K, (e.side K ∩ f.side K).Nonempty) :
    e = f := by
  have hs : e.side = f.side := by
    funext K
    obtain ⟨y,hyE,hyF⟩ := h K
    obtain ⟨p,hpMem,hp⟩ := e.component K
    obtain ⟨q,hqMem,hq⟩ := f.component K
    rw [hp] at hyE
    rw [hq] at hyF
    have hc (a : X) (ha : a ∈ K.valᶜ)
        (hy : y ∈ connectedComponentIn K.valᶜ a) :
        connectedComponentIn K.valᶜ a = connectedComponentIn K.valᶜ y := by
      have hs₁ := isPreconnected_connectedComponentIn.subset_connectedComponentIn
        hy (connectedComponentIn_subset _ _)
      have hs₂ := isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (hs₁ (mem_connectedComponentIn ha)) (connectedComponentIn_subset _ _)
      exact hs₁.antisymm hs₂
    exact hp.trans ((hc p hpMem hyE).trans ((hc q hqMem hyF).symm.trans hq.symm))
  cases e
  cases f
  cases hs
  rfl

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualDistinguishedOrbitEnd_unique
    (H : ClassificationInput (M:=M) (S:=S))
    {e f : TopologicalEnd (OrbitSpace H.flow H.outside)}
    (he : IsDistinguishedOrbitEnd H.flow H.outside H.selectedEnd.ι e)
    (hf : IsDistinguishedOrbitEnd H.flow H.outside H.selectedEnd.ι f) : e = f := by
  apply actualTopologicalEnd_eq_of_commonSides e f
  intro K
  obtain ⟨R,heR⟩ := he K
  obtain ⟨S,hfS⟩ := hf K
  let B := max H.R (max R S)
  have hB : 0 ≤ B := (H.selectedEnd.R₀_pos.trans H.beyond_original_radius).le.trans
    (le_max_left _ _)
  obtain ⟨x,hx⟩ := (actualFarSpatialTail_pathConnected B hB).nonempty
  obtain ⟨hxE,hxE'⟩ := heR x ((le_max_left R S).trans_lt ((le_max_right H.R _).trans_lt hx))
  obtain ⟨hxF,hxF'⟩ := hfS x ((le_max_right R S).trans_lt ((le_max_right H.R _).trans_lt hx))
  refine ⟨Quotient.mk (orbitSetoid H.flow H.outside) ⟨H.selectedEnd.ι x,hxE⟩,hxE',?_⟩
  exact hxF'

end EMClassification

#print axioms EMClassification.actualTopologicalEnd_eq_of_commonSides
#print axioms EMClassification.ClassificationInput.actualDistinguishedOrbitEnd_unique
