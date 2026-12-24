import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_COMPACT_MASK_GLOBAL_HOLDER
import TOD4_GRAPH_ACTUAL_FILLING_WRITE_COMPACT_PHYSICAL_CORE

/-! Produce true Euclidean mollifiers of each physical
partition term. The bound uses exactly the original scalar
restricted to the written core and the fixed physical mask. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric
open scoped Topology Manifold ContDiff
noncomputable section
variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]

theorem actualFilling_physical_partition_term_has_written_smooth_approximation
    (e : OpenPartialHomeomorph B SpaceModel)
    (he : ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ e.symm e.target)
    (S : Set SpaceModel) (χ : B→ℝ) (χC : ContMDiff CutModel 𝓘(ℝ) ∞ χ)
    (χK : HasCompactSupport χ) (χS : tsupport χ⊆e.source∩e ⁻¹' interior S)
    (α : ℝ) (α₀ : 0<α) (α₁ : α≤1) :
    ∃ K≥0,∀ f : B→ℝ,∀ F≥0,ActualGraphLocalScalarHolderBound S α F (f∘e.symm)→
      ∃ q : ℕ→SpaceModel→ℝ,(∀ n,ContDiff ℝ ∞ (q n)) ∧
        TendstoUniformly q (actualFillingWriteCompactChart e (fun y=>χ y*f y)) atTop ∧
        ∀ n,actualNewtonScalarHolderBound α (2*K*F) (q n) := by
  classical
  let k := actualFillingWriteCompactChart e χ
  have X := actualFilling_written_compact_chart_same_smooth e he χ χC χK (χS.trans inter_subset_left)
  obtain ⟨K,K₀,kh⟩ := actualFilling_true_smooth_compact_mask_global_Holder k
    (X.1.of_le (by simp)) X.2.1 α α₀ α₁
  have k0 (y : SpaceModel) (hy : y∉S) : k y=0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro Y
    obtain ⟨x,hx,rfl⟩ := X.2.2.1 Y
    exact hy (interior_subset (χS hx).2)
  refine ⟨K,K₀,?_⟩
  intro f F F₀ fH
  have E : (fun y=>k y*(f∘e.symm) y)=actualFillingWriteCompactChart e (fun y=>χ y*f y) := by
    funext y
    by_cases Y : y∈e.target
    · simp only [k,actualFillingWriteCompactChart,piecewise_eq_of_mem _ _ _ Y,Function.comp_apply]
    · simp only [k,actualFillingWriteCompactChart,piecewise_eq_of_notMem _ _ _ Y,zero_mul]
  rw [←E]
  exact actualFilling_localized_Holder_load_has_same_uniform_smooth_approximants S k (f∘e.symm)
    α K F α₀ K₀ F₀ k0 X.2.1 kh fH

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_physical_partition_term_has_written_smooth_approximation