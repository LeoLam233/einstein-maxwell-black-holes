import TOD6_HORIZON_PHYSICAL_GRAPH_RESTRICT_INTEGRABLE_R2
import TOD6_HORIZON_MOSER_ACTUAL_LOG_VECTOR_TEST_R3

open Set Filter Function MeasureTheory
open scoped Topology BigOperators
namespace EMClassification
noncomputable section

theorem horizon_actual_divergence_flux_integrable_on_compact
    (A : SpaceModel → Fin 3 → Fin 3 → ℝ) (b : SpaceModel → Fin 3 → ℝ)
    (v : SpaceModel → ℝ) {L : NNReal} (hv : LipschitzWith L v)
    {K : Set SpaceModel} (hK : IsCompact K)
    {V MB : ℝ} (hV : ∀ x, |v x| ≤ V) (hB : 0 ≤ MB)
    (hA : ∀ i j, ContinuousOn (fun x => A x i j) K)
    (hb : ∀ i, AEStronglyMeasurable (fun x => b x i) ((volume : Measure SpaceModel).restrict K))
    (hBb : ∀ x ∈ K, ∀ i, |b x i| ≤ MB) :
    ∀ i : Fin 3, IntegrableOn (fun x =>
      (∑ j : Fin 3, A x i j*fderiv ℝ v x (horizonWrittenBasis j))+b x i*v x) K volume := by
  intro i
  let μ := (volume : Measure SpaceModel).restrict K
  have hDer (j : Fin 3) :
      Integrable (fun x => A x i j*fderiv ℝ v x (horizonWrittenBasis j)) μ := by
    apply horizon_actual_compact_continuous_times_bounded_integrable volume hK _ _ (hA i j)
      (measurable_fderiv_apply_const ℝ v _).aestronglyMeasurable
      (show (0:ℝ) ≤ L by positivity)
    apply Eventually.of_forall
    intro x
    rw [← Real.norm_eq_abs]
    have hU : ‖horizonWrittenBasis j‖ = 1 :=
      (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one j
    exact ((fderiv ℝ v x).le_opNorm _).trans (by
      rw [hU,mul_one]
      exact norm_fderiv_le_of_lipschitz ℝ hv)
  have hDr : Integrable (fun x => b x i*v x) μ := by
    let : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    apply memLp_one_iff_integrable.mp
    refine MemLp.of_bound ((hb i).mul hv.continuous.aestronglyMeasurable) (MB*V) ?_
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure SpaceModel)) hK.measurableSet] with x hx
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hBb x hx i) (hV x) (abs_nonneg _) hB
  simp only [IntegrableOn,Fin.sum_univ_three]
  exact (((hDer 0).add (hDer 1)).add (hDer 2)).add hDr

end
end EMClassification
#print axioms EMClassification.horizon_actual_divergence_flux_integrable_on_compact
