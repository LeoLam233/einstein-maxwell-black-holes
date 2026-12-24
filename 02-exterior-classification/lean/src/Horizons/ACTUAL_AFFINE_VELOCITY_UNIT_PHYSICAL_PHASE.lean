import TOD6_HORIZON_ACTUAL_ORIGINAL_UNIT_NULL_PHASE_PHYSICAL_R2

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Positive normalization of the original written affine null
velocity lies in the same genuine physical unit phase, with the
original future direction and unchanged base point in the compact cut. -/
theorem ClassificationInput.actual_affine_null_velocity_enters_original_unit_phase
    (H : ClassificationInput (M:=M) (S:=S)) (O : (x : M) → TVec x)
    (K : Set M) (p : M) (z v : SpaceTimeModel)
    (hz : z ∈ (extChartAt STModel p).target)
    (hK : (extChartAt STModel p).symm z ∈ K)
    (hA : 0 < H.originalAuxiliaryNullMetric O p z v v)
    (hNull : chartB (coordTensor H.g p) z v v = 0)
    (hF : chartB (coordTensor H.g p) z v (writtenTime H.timeDirection p z) ≤ 0) :
    let a := Real.sqrt (H.originalAuxiliaryNullMetric O p z v v)
    let c : OriginalHorizonPhase M := ⟨phaseOut p (z,a⁻¹ • v)⟩
    c ∈ H.originalAuxUnitNullPhysicalPhase O K := by
  dsimp only
  let Q := H.originalAuxiliaryNullMetric O p z
  let a := Real.sqrt (Q v v)
  let c : OriginalHorizonPhase M := ⟨phaseOut p (z,a⁻¹ • v)⟩
  have hc : c.raw.1 ∈ (extChartAt STModel p).source :=
    (extChartAt STModel p).map_target hz
  apply (H.original_aux_unit_null_phase_written_slots O p c hc K).mpr
  have hRead : phaseIn p c.raw = (z,a⁻¹ • v) := phaseIn_out p hz
  rw [hRead]
  have ha : 0 < a := Real.sqrt_pos.mpr hA
  have hSq : a^2 = Q v v := Real.sq_sqrt hA.le
  refine ⟨hK,?_,?_,?_⟩
  · change Q (a⁻¹ • v) (a⁻¹ • v) = 1
    simp only [map_smul,smul_apply,smul_eq_mul]
    rw [←hSq]
    field_simp
  · simp only [map_smul,smul_apply,smul_eq_mul,hNull,mul_zero]
  · simpa only [map_smul,smul_apply,smul_eq_mul] using
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ha.le) hF

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_affine_null_velocity_enters_original_unit_phase
