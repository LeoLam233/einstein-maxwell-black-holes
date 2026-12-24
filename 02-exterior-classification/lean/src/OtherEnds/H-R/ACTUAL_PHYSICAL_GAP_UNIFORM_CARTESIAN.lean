import TOD6_OTHER_END_ACTUAL_WHOLE_MARKED_METRIC_UPPER
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Separation in the original cut metric implies Euclidean
separation in the very same original marked coordinates, uniformly
even if the points run out of every compact set. -/
theorem ClassificationInput.other_end_actual_physical_gap_yields_uniform_cartesian_gap
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε > 0, ∀ x, E.R₀ < ‖x‖ → ∀ v w : SpaceModel,
      δ^2 ≤ H.g (E.ι x) (mfderiv CutModel STModel E.ι x (v-w))
        (mfderiv CutModel STModel E.ι x (v-w)) → ε ≤ dist v w := by
  obtain ⟨C,hC,hUpper⟩ := H.other_end_actual_whole_marked_metric_uniform_upper E
  refine ⟨δ / Real.sqrt C, div_pos hδ (Real.sqrt_pos.mpr hC), ?_⟩
  intro x hx v w hh
  rw [dist_eq_norm]
  have hA := hh.trans (hUpper x hx (v-w))
  have hB : δ ≤ Real.sqrt C * ‖v-w‖ := by
    have he : (Real.sqrt C * ‖v-w‖)^2 = C*‖v-w‖^2 := by
      rw [mul_pow,Real.sq_sqrt hC.le]
    nlinarith only [hA,he,mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg (v-w)),hδ]
  exact (div_le_iff₀ (Real.sqrt_pos.mpr hC)).mpr (by simpa only [mul_comm] using hB)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_physical_gap_yields_uniform_cartesian_gap