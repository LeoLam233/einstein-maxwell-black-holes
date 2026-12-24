import TOD6_HORIZON_ACTUAL_ORIGINAL_UNIT_NULL_MINIMAL_FLOW_R2
import TOD6_HORIZON_ACTUAL_ORIGINAL_UNIT_NULL_PHASE_FUTURE_R2
import TOD6_HORIZON_ACTUAL_PHYSICAL_TAIL_FLOW_NORMALIZED_ALL_TIMES
import TOD6_HORIZON_ACTUAL_ORIGINAL_NULL_PHASE_CAUSAL_REACH_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The minimal invariant limit of the original one-sided null
curve has two-sided physical null orbits, with causal reach in
the actual ambient metric along positive time. -/
theorem ClassificationInput.original_unit_null_actual_compact_minimal_normalized_causal_flow
    (H : ClassificationInput (M:=M) (S:=S)) (O : (x : M) → TVec x)
    (K : Set M) (hK : IsCompact K)
    (hV : ∀ p z, z ∈ (extChartAt STModel p).target → ContDiffAt ℝ ∞ (writtenTime O p) z)
    (hT : ∀ x ∈ K, H.g x (O x) (O x) < 0)
    (c : ℝ → M × SpaceTimeModel) (h : ∀ t > 0, H.OriginalNormalizedNullAt O c t)
    (hOrbit : ∀ t ≥ 0, (⟨c t⟩ : OriginalHorizonPhase M) ∈ H.originalAuxUnitNullPhysicalPhase O K) :
    let A := horizonActualOneSidedPhaseTail (fun s => (⟨c s⟩ : OriginalHorizonPhase M))
    let P : A → M := fun x => x.val.raw.1
    (∀ x : A, P x ∈ K) ∧
    ∃ φ : StationaryFlow A, (∀ s, Continuous (φ.eval s)) ∧
      (∀ x t, H.OriginalNormalizedNullAt O (fun s => (φ.eval s x).val.raw) t) ∧
      (∀ t ≥ 0, ∀ x, CausalReach H.g H.timeDirection (P x) (P (φ.eval t x))) ∧
      ∃ L : Set A, IsCompact L ∧ L.Nonempty ∧
        (∀ s, MapsTo (φ.eval s) L L) ∧
        ∀ B : Set A, IsCompact B → B.Nonempty → B ⊆ L →
          (∀ s, MapsTo (φ.eval s) B B) → B = L := by
  dsimp only
  obtain ⟨hSub,φ,hφ,hShift,L,hLC,hLN,hInv,hMin⟩ :=
    H.original_unit_null_actual_compact_minimal_flow O K hK hV hT c h hOrbit
  have hAll := H.original_physical_tail_flow_normalized_all_times O K hV hT c h hSub φ hShift
  refine ⟨fun x => (hSub x.val x.property).1,φ,hφ,hAll,?_,L,hLC,hLN,hInv,hMin⟩
  intro t ht x
  let d := fun r => (φ.eval r x).val.raw
  have hN := H.original_physical_tail_flow_normalized_all_times O K hV hT c h hSub φ hShift
  have hCone (s : ℝ) : FutureCausal H.g H.timeDirection (d s).1 (d s).2 :=
    H.original_aux_unit_null_physical_phase_future O K _ (hSub _ (φ.eval s x).property)
  have hc := H.original_normalized_null_phase_causal_reach O d (hN x) hCone 0 t ht
  simpa only [d,φ.zero] using hc

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_unit_null_actual_compact_minimal_normalized_causal_flow
