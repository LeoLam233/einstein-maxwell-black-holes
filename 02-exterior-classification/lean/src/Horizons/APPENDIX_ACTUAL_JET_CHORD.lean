import TOD6_HORIZON_APPENDIX_ACTUAL_FLUX_ADAPTER_R2
import TOD6_HORIZON_COMPACT_LIPSCHITZ_FDERIV_MEMLP_R3

open Set Filter Function Metric
open scoped Topology ContDiff BigOperators
namespace EMClassification
noncomputable section

theorem horizon_appendix_endUnitAxis_norm (j : Fin 3) : ‖endUnitAxis j‖ = 1 := by
  rw [endUnitAxis_basis]
  exact (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one j

theorem horizon_appendix_actual_jet_gradient_norm (b : SpaceModel → ℝ)
    {C : NNReal} (hb : LipschitzWith C b) (x : SpaceModel) :
    ‖(horizonAppendixActualJet b x).2.2‖ ≤ 3*(C : ℝ) := by
  change ‖∑ j : Fin 3,fderiv ℝ b x (endUnitAxis j) • endUnitAxis j‖ ≤ _
  calc
    _ ≤ ∑ j : Fin 3, ‖fderiv ℝ b x (endUnitAxis j) • endUnitAxis j‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j : Fin 3, (C : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul,horizon_appendix_endUnitAxis_norm,mul_one]
      simpa only [horizon_appendix_endUnitAxis_norm,mul_one] using
        ((fderiv ℝ b x).le_opNorm (endUnitAxis j)).trans
          (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hb) (norm_nonneg _))
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]

theorem horizon_appendix_actual_jet_chord_compact
    (b : SpaceModel → ℝ) {C : NNReal} (hb : LipschitzWith C b)
    {r t : ℝ} {x y : SpaceModel} (hx : x ∈ closedBall 0 r) (hy : y ∈ closedBall 0 r)
    (hxB : b x ∈ Icc (-t) t) (hyB : b y ∈ Icc (-t) t) :
    segment ℝ (horizonAppendixActualJet b x) (horizonAppendixActualJet b y) ⊆
      closedBall (0:SpaceModel) r ×ˢ (Icc (-t) t ×ˢ closedBall (0:SpaceModel) (3*(C:ℝ))) := by
  apply ((convex_closedBall _ _).prod ((convex_Icc _ _).prod (convex_closedBall _ _))).segment_subset
  · exact ⟨hx,hxB,by simpa only [mem_closedBall,dist_zero_right] using horizon_appendix_actual_jet_gradient_norm b hb x⟩
  · exact ⟨hy,hyB,by simpa only [mem_closedBall,dist_zero_right] using horizon_appendix_actual_jet_gradient_norm b hb y⟩

end
end EMClassification
#print axioms EMClassification.horizon_appendix_actual_jet_chord_compact
