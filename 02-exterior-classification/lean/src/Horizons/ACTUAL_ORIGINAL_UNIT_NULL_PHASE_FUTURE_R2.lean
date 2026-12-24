import TOD6_HORIZON_ACTUAL_ORIGINAL_UNIT_NULL_PHASE_PHYSICAL_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_ORIGINAL_TRANSVERSE_PAST_NO_FRAME_R3

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The closed orientation inequality in compactness becomes
strict on the physical unit null phase. -/
theorem ClassificationInput.original_aux_unit_null_physical_phase_future
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M) → TVec x)
    (K : Set M) (z : OriginalHorizonPhase M)
    (hz : z ∈ H.originalAuxUnitNullPhysicalPhase V K) :
    FutureCausal H.g H.timeDirection z.raw.1 z.raw.2 := by
  have h0 : z.raw.2 ≠ 0 := by
    intro hp
    have hU := hz.2.1
    rw [hp,map_zero] at hU
    norm_num at hU
  have hN := hz.2.2.1.le
  refine ⟨hN,lt_of_le_of_ne hz.2.2.2 ?_⟩
  intro he
  exact (not_le_of_gt (H.timelike_direction z.raw.1))
    (actualLorentz_causalPerp_nonnegative H.g H.lorentz z.raw.1 z.raw.2
      (H.timeDirection z.raw.1) h0 hN he)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_aux_unit_null_physical_phase_future
