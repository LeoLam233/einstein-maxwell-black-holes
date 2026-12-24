import TOD6_HORIZON_ACTUAL_GENUINE_PHASE_TOPOLOGY_R2
import Mathlib.Topology.Homeomorph.Lemmas

open Set Function Topology
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- An actual compact written buffer gives a compact set of genuine
physical tangent states, with no unidentified quotient at the seam. -/
theorem original_horizon_phase_compact_chart_image
    (p : M) (C : Set GeodesicState) (hC : IsCompact C)
    (hRoom : ∀ q ∈ C, q.1 ∈ (extChartAt STModel p).target) :
    IsCompact ((fun q => (⟨ClassificationInput.phaseOut p q⟩ : OriginalHorizonPhase M)) '' C) := by
  let D := {q : GeodesicState // q.1 ∈ (extChartAt STModel p).target}
  let C' : Set D := Subtype.val ⁻¹' C
  have hE : IsInducing (Subtype.val : D → GeodesicState) := ⟨rfl⟩
  have hEq : Subtype.val '' C' = C := by
    ext q
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz
    · intro hq
      exact ⟨⟨q,hRoom q hq⟩,hq,rfl⟩
  have hc' : IsCompact C' := hE.isCompact_iff.mpr (hEq.symm ▸ hC)
  have h := hc'.image (original_horizon_phase_chart_write_continuous p)
  convert h using 1
  ext q
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,hRoom z hz⟩,hz,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z.val,hz,rfl⟩

end
end EMClassification
#print axioms EMClassification.original_horizon_phase_compact_chart_image
