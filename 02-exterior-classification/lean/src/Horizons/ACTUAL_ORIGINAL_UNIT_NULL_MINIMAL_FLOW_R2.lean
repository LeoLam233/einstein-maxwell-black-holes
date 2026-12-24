import TOD6_HORIZON_ACTUAL_ORIGINAL_UNIT_NULL_PHASE_GERM_R3

import TOD6_HORIZON_ACTUAL_GENUINE_PHASE_HAUSDORFF

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- C30R compact-limit construction for the actual forward
unit-normalized null curve over an original compact truncation.
In particular the projection of every limiting phase stays in
that same compact physical truncation. -/
theorem ClassificationInput.original_unit_null_actual_compact_minimal_flow
    (H : ClassificationInput (M:=M) (S:=S)) (O : (x : M) → TVec x)
    (K : Set M) (hK : IsCompact K)
    (hV : ∀ p z, z ∈ (extChartAt STModel p).target → ContDiffAt ℝ ∞ (writtenTime O p) z)
    (hT : ∀ x ∈ K, H.g x (O x) (O x) < 0)
    (c : ℝ → M × SpaceTimeModel) (h : ∀ t > 0, H.OriginalNormalizedNullAt O c t)
    (hOrbit : ∀ t ≥ 0, (⟨c t⟩ : OriginalHorizonPhase M) ∈ H.originalAuxUnitNullPhysicalPhase O K) :
    let zc : ℝ → OriginalHorizonPhase M := fun t => ⟨c t⟩
    let A := horizonActualOneSidedPhaseTail zc
    (∀ y ∈ A, y ∈ H.originalAuxUnitNullPhysicalPhase O K) ∧
    ∃ φ : StationaryFlow A, (∀ s, Continuous (φ.eval s)) ∧
      (∀ s x, HorizonActualCofinalShift zc s x.val (φ.eval s x).val) ∧
      ∃ L : Set A, IsCompact L ∧ L.Nonempty ∧
        (∀ s, MapsTo (φ.eval s) L L) ∧
        ∀ B : Set A, IsCompact B → B.Nonempty → B ⊆ L →
          (∀ s, MapsTo (φ.eval s) B B) → B = L := by
  dsimp only
  let _ : T2Space (OriginalHorizonPhase M) := H.original_horizon_phase_t2
  let zc : ℝ → OriginalHorizonPhase M := fun t => ⟨c t⟩
  let W := H.originalAuxUnitNullPhysicalPhase O K
  have hComp : IsCompact W := H.original_auxiliary_unit_null_physical_phase_compact O K hK hV hT
  have hSub := (horizon_actual_one_sided_phase_tail_nonempty_compact zc W hComp hOrbit).2.2
  refine ⟨hSub,?_⟩
  apply horizon_actual_cofinal_shift_minimal_compact zc W hComp hOrbit
  intro y hy
  obtain ⟨p,U,τ,F,_hp,hU,hyU,hτ,hG⟩ := H.original_unit_null_physical_phase_actual_germ
    O K hV hT c h y (hSub hy)
  refine ⟨U,τ,hU,hyU,hτ,?_⟩
  intro w hw s hs
  exact ⟨⟨phaseOut p (F (phaseIn p w.raw,s))⟩,(hG w hw s (abs_lt.mp hs)).2.2⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_unit_null_actual_compact_minimal_flow
