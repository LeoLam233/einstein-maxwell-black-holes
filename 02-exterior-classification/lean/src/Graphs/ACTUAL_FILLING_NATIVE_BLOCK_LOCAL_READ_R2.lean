import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_GRADIENT_OVERLAP_R2
import TOD4_GRAPH_ACTUAL_FILLING_PIECEWISE_ELLIPTIC_OPERATOR_R5

/-! Localization of the native block energy. The chart metric is
the actual induced graph h, possibly different from the metric
used to define the fixed reference measure. The coefficient w
is the common scalar pressure and density ratio. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Matrix TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators InnerProductSpace
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [Fintype ι]

theorem actualFilling_native_block_reads_same_true_local_smooth_energy
    (H : ActualSpatialMetricAtlas B)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (H.chart p).symm (H.chart p).target)
    (p : ι→B) (β : ι→B→ℝ)
    (βS : ∀ k,tsupport (β k)⊆(H.chart (p k)).source)
    (u v : B→ℝ) (U : ContMDiff CutModel 𝓘(ℝ) ∞ u) (V : ContMDiff CutModel 𝓘(ℝ) ∞ v)
    (S : ι→Set B) (a : B→ι→Matrix Ix3 Ix3 ℝ) (κ : ℝ)
    (x q : B) (hx : x∈(H.chart q).source) (w : ℝ)
    (active : ∀ k,tsupport (β k)⊆S k)
    (same : ∀ k,x∈S k→a x k=w • ((H.metric (p k) (H.chart (p k) x))⁻¹))
    (one : ∑ k,(β k x)^2=1) :
    let e := fun k=>H.chart (p k)
    let h := H.metric q (H.chart q x)
    inner ℝ (actualFillingBlockOperator (actualFillingChartBlock S a κ x)
      (actualFillingWeightedGradient e β u x)) (actualFillingWeightedGradient e β v x)=
      w*actualFillingWrittenInverseEnergy h⁻¹
        (actualFillingChartGradient (H.chart q) u x) (actualFillingChartGradient (H.chart q) v x) := by
  classical
  intro e h
  rw [actualFilling_actual_block_operator_read]
  refine actualFilling_actual_same_global_energy_density _ _ _ _ _ _ _ one ?_
  intro k hk
  have s : x∈tsupport (β k) := subset_tsupport _ hk
  have E := actualFilling_chart_block_selected_physical S a κ x k (active k s)
  rw [E,same k (active k s)]
  have Q := actualFilling_native_inverse_energy_same_original_overlap H he u v U V (p k) q x
    ⟨βS k s,hx⟩ w
  rw [←Q,actualFilling_written_inverse_energy_reads_slots]
  simp only [Matrix.smul_apply,smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_block_reads_same_true_local_smooth_energy
