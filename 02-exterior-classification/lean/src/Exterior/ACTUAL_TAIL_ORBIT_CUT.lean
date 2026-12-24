import DOC_ACTUAL_FLOWBOX_ORBIT_PROJECTION_R2

open Set
open scoped Manifold ContDiff
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualTailOrbitUniqueCut
    (H : ClassificationInput (M:=M) (S:=S)) (x : SpaceModel) (hx : H.R < ‖x‖) :
    let z := H.selectedEnd.ι x
    let p₀ := H.originalTailStationaryLine z ⟨x,hx,rfl⟩ 0
    p₀ ∈ H.cutInExterior ∧
      ∀ p : H.outside, p ∈ H.cutInExterior →
        H.actualOrbitProjection p = H.actualOrbitProjection p₀ → p = p₀ := by
  let z := H.selectedEnd.ι x
  have hz : z ∈ endTail H.selectedEnd.ι H.R := ⟨x,hx,rfl⟩
  let p₀ := H.originalTailStationaryLine z hz 0
  have cut₀ : p₀ ∈ H.cutInExterior := by
    change H.flow.eval 0 z ∈ range H.cut.inclusion
    rw [H.flow.zero]
    exact ⟨H.selectedEnd.cutChart x,(H.selectedEnd.sameCut (H.beyond_original_radius.trans hx)).symm⟩
  have forget {p q : H.outside} (h : CausalIn H.g H.timeDirection H.outside p q) :
      CausalReach H.g H.timeDirection p.val q.val := by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h ih =>
        obtain ⟨c,h0,h1,_,hc,hd⟩ := h
        exact ih.tail ⟨c,h0,h1,hc,hd⟩
  refine ⟨cut₀,?_⟩
  intro p hp same
  obtain ⟨t,ht⟩ := Quotient.exact same.symm
  have he : H.flow.eval t z = p.val := by
    change H.flow.eval t (H.flow.eval 0 z) = p.val at ht
    simpa only [H.flow.zero] using ht
  have line : ∀ ⦃a b : ℝ⦄, a < b →
      Chronological H.g H.timeDirection (H.flow.eval a z) (H.flow.eval b z) := by
    intro a b hab
    exact actualStationaryLine_chronological H.g H.timeDirection H.flow H.T
      H.complete_generator z (H.futureGeneratorOnOriginalTailOrbit hz) hab
  rcases lt_trichotomy t 0 with h | h | h
  · have ch := line h
    rw [he] at ch
    exact Subtype.ext (H.cut.acausal p.val hp p₀.val cut₀
      (forget (H.outside_causal_of_chronological ch)))
  · apply Subtype.ext
    exact he.symm.trans (congrArg (fun s => H.flow.eval s z) h)
  · have ch := line h
    rw [he] at ch
    exact (Subtype.ext (H.cut.acausal p₀.val cut₀ p.val hp
      (forget (H.outside_causal_of_chronological ch)))).symm

end EMClassification

#print axioms EMClassification.ClassificationInput.actualTailOrbitUniqueCut
