import TOD6_HORIZON_ACTUAL_ORIGINAL_UNIT_NULL_BUFFER_COMPACT
import TOD6_HORIZON_ACTUAL_ORIGINAL_UNIT_NULL_PHASE_PHYSICAL_R2
import TOD6_HORIZON_ACTUAL_COMPACT_BASE_FINITE_WRITTEN_BUFFERS_R3

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Compactness of the genuine future null unit phase over K,
on its actual tangent topology. The finite chart union is proved
equal to the original physical subset, not a substitute carrier. -/
theorem ClassificationInput.original_auxiliary_unit_null_physical_phase_compact
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M) → TVec x)
    (K : Set M) (hK : IsCompact K)
    (hV : ∀ p z, z ∈ (extChartAt STModel p).target → ContDiffAt ℝ ∞ (writtenTime V p) z)
    (ht : ∀ x ∈ K, H.g x (V x) (V x) < 0) :
    IsCompact (H.originalAuxUnitNullPhysicalPhase V K) := by
  classical
  obtain ⟨I,C,hC,hCov⟩ := horizon_actual_compact_base_finite_written_buffers K hK
  let W := fun p : M => {q : GeodesicState | q.1 ∈ C p ∧
    H.originalAuxiliaryNullMetric V p q.1 q.2 q.2 = 1 ∧
    chartB (coordTensor H.g p) q.1 q.2 q.2 = 0 ∧
    chartB (coordTensor H.g p) q.1 q.2 (writtenTime H.timeDirection p q.1) ≤ 0}
  let P := fun p : (I : Set M) => (fun q => (⟨phaseOut (p:M) q⟩ : OriginalHorizonPhase M)) '' W p
  have hComp (p : (I : Set M)) : IsCompact (P p) := by
    have hp := hC p p.property
    exact H.original_auxiliary_null_phase_compact_on_actual_written_buffer V p (C p) hp.1 hp.2.1
      (fun z hz => hV p z (hp.2.1 hz)) (fun z hz => ht _ (hp.2.2 z hz))
  have hEq : (⋃ p, P p) = H.originalAuxUnitNullPhysicalPhase V K := by
    ext x
    constructor
    · intro hx
      obtain ⟨p,hp⟩ := mem_iUnion.mp hx
      obtain ⟨q,hq,rfl⟩ := hp
      have hC' := hC p p.property
      have hqT := hC'.2.1 hq.1
      have hSrc : (phaseOut (p:M) q).1 ∈ (extChartAt STModel (p:M)).source :=
        (extChartAt STModel (p:M)).map_target hqT
      have hRead := (H.original_aux_unit_null_phase_written_slots V p ⟨phaseOut (p:M) q⟩ hSrc K).mpr
      exact hRead (by
        change (phaseOut (p:M) q).1 ∈ K ∧ _
        rw [phaseIn_out (p:M) hqT]
        exact ⟨hC'.2.2 q.1 hq.1,hq.2⟩)
    · intro hx
      have hBase : x.raw.1 ∈ K := hx.1
      obtain ⟨p,hp,hSrc,hq⟩ := hCov x.raw.1 hBase
      have hSlots := (H.original_aux_unit_null_phase_written_slots V p x hSrc K).mp hx
      refine mem_iUnion.mpr ⟨⟨p,hp⟩,phaseIn p x.raw,⟨hq,hSlots.2⟩,?_⟩
      exact (congrArg OriginalHorizonPhase.mk (phaseOut_in p hSrc)).trans (by cases x; rfl)
  exact hEq ▸ isCompact_iUnion hComp

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_auxiliary_unit_null_physical_phase_compact
