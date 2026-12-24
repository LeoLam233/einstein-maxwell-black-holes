import TOD6_HORIZON_GENERATOR_TUBE_HEIGHT_INEQUALITIES_R2

open Set Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def horizonGeneratorSliceHeightCorrection (l : E →L[ℝ] ℝ) (H N : E) : ℝ :=
  -(l H) / l N

theorem horizon_generator_actual_slice_velocity_unique
    (l : E →L[ℝ] ℝ) (H N : E) (hN : l N ≠ 0) :
    ∃! om : ℝ, l (H+om • N) = 0 := by
  refine ⟨horizonGeneratorSliceHeightCorrection l H N,?_,?_⟩
  · simp only [horizonGeneratorSliceHeightCorrection,map_add,map_smul,smul_eq_mul,
      div_mul_cancel₀ _ hN,add_neg_cancel]
  · intro om hom
    apply (eq_div_iff hN).2
    simp only [map_add,map_smul,smul_eq_mul] at hom
    linarith

theorem horizon_generator_actual_slice_velocity_contDiffAt
    (L : E → E →L[ℝ] ℝ) (H N : E → E) (x : E)
    (hL : ContDiffAt ℝ 1 L x) (hH : ContDiffAt ℝ 1 H x) (hN : ContDiffAt ℝ 1 N x)
    (hT : L x (N x) ≠ 0) :
    ContDiffAt ℝ 1 (fun y => H y + horizonGeneratorSliceHeightCorrection (L y) (H y) (N y) • N y) x :=
  hH.add (((hL.clm_apply hH).neg.div (hL.clm_apply hN) hT).smul hN)

end
end EMClassification
#print axioms EMClassification.horizon_generator_actual_slice_velocity_unique
#print axioms EMClassification.horizon_generator_actual_slice_velocity_contDiffAt