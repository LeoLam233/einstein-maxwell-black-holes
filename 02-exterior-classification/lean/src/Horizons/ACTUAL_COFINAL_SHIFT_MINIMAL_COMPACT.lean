import TOD6_HORIZON_ACTUAL_COFINAL_SHIFT_FLOW
import TOD6_HORIZON_ACTUAL_COFINAL_SHIFT_COMMON_TIME
import TOD6_HORIZON_MINIMAL_COMPACT_INVARIANT_SET

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

/-- The limiting phases of one confined original trajectory admit
a nonempty minimal compact invariant set. Compatibility, extended
times, and continuity come from the same cofinal visits, not from
an assumed globally defined geodesic flow. -/
theorem horizon_actual_cofinal_shift_minimal_compact
    (c : ℝ → Y) (K : Set Y) (hK : IsCompact K)
    (hOrbit : ∀ t ≥ (0:ℝ), c t ∈ K)
    (hLocal : ∀ x ∈ horizonActualOneSidedPhaseTail c,
      ∃ (U : Set Y) (τ : ℝ), IsOpen U ∧ x ∈ U ∧ 0 < τ ∧
        ∀ y ∈ U, ∀ s : ℝ, |s| < τ → ∃ z, HorizonActualCofinalShift c s y z) :
    ∃ φ : StationaryFlow (horizonActualOneSidedPhaseTail c),
      (∀ s, Continuous (φ.eval s)) ∧
      (∀ s x, HorizonActualCofinalShift c s x.val (φ.eval s x).val) ∧
      ∃ A : Set (horizonActualOneSidedPhaseTail c), IsCompact A ∧ A.Nonempty ∧
        (∀ s, MapsTo (φ.eval s) A A) ∧
        ∀ B : Set (horizonActualOneSidedPhaseTail c), IsCompact B → B.Nonempty → B ⊆ A →
          (∀ s, MapsTo (φ.eval s) B B) → B = A := by
  obtain ⟨hne,hA,_⟩ := horizon_actual_one_sided_phase_tail_nonempty_compact c K hK hOrbit
  obtain ⟨φ,hφ,hShift⟩ := horizon_actual_cofinal_shift_flow c
    (horizon_actual_cofinal_shift_common_time c hA hLocal)
  let _ : CompactSpace (horizonActualOneSidedPhaseTail c) := isCompact_iff_compactSpace.mp hA
  obtain ⟨x,hx⟩ := hne
  have hUniv : (univ : Set (horizonActualOneSidedPhaseTail c)).Nonempty := ⟨⟨x,hx⟩,mem_univ _⟩
  obtain ⟨A,hAC,hAN,_hSub,hAIL,hMin⟩ := horizon_compact_invariant_has_minimal φ univ isCompact_univ hUniv
    (fun _ _ _ => mem_univ _)
  exact ⟨φ,hφ,hShift,A,hAC,hAN,hAIL,hMin⟩

end
end EMClassification
#print axioms EMClassification.horizon_actual_cofinal_shift_minimal_compact
