import NULL_AREA_ACTUAL_DISTRIBUTION_STATIONARY
import NULL_AREA_ACTUAL_VOLUME_STATIONARY_GLOBAL

open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem nullArea_test_tsupport_homeomorph (e : X ≃ₜ Y) (f : Y → ℝ) :
    tsupport (f ∘ e) = e ⁻¹' tsupport f := by
  change closure (e ⁻¹' support f) = e ⁻¹' closure (support f)
  rw [e.isEmbedding.closure_eq_preimage_closure_image,image_preimage_eq _ e.surjective]

theorem nullArea_test_hasCompactSupport_homeomorph (e : X ≃ₜ Y) {f : Y → ℝ}
    (h : HasCompactSupport f) : HasCompactSupport (f ∘ e) := by
  change IsCompact (tsupport (f ∘ e))
  rw [nullArea_test_tsupport_homeomorph]
  have he : e.symm '' tsupport f = e ⁻¹' tsupport f := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change e (e.symm y) ∈ tsupport f
      rwa [e.apply_symm_apply]
    · intro hx
      exact ⟨e x,hx,e.symm_apply_apply x⟩
  rw [← he]
  exact h.image e.symm.continuous

end
end EMClassification
#print axioms EMClassification.nullArea_test_tsupport_homeomorph
#print axioms EMClassification.nullArea_test_hasCompactSupport_homeomorph
