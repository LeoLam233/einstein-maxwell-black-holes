import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_MEAN_APPROXIMATION_R2
import TOD4_SCHAUDER_ACTUAL_HOLDER_SCALAR_ARITHMETIC_R2

/-! Exact physical mean correction completes the approximation
of the original large Hölder forcing. The output is smooth and
genuinely in the fixed mean-zero core, and keeps every actual
receiving chart's Hölder seminorm while at most doubling the
supremum price. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric
open EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction ENNReal
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B]

theorem actualFilling_same_Holder_load_approximants_after_true_physical_mean
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (S : ι→Set SpaceModel) (e : ι→SpaceModel→B)
    (f : B→ᵇℝ) (fZ : (∫ x,f x ∂A.volume)=0)
    (u : ℕ→B→ℝ) (uS : ∀ n,ContMDiff CutModel 𝓘(ℝ) ∞ (u n))
    (U : TendstoUniformly u f atTop)
    (α C : ℝ) (C₀ : 0≤C) (uB : ∀ n x,|u n x|≤C)
    (uh : ∀ n i,ActualGraphLocalScalarHolderBound (S i) α C (u n∘e i)) :
    let v := fun n=>actualFillingSubtractPhysicalMean A.volume (u n)
    (∀ n,v n∈actualFillingSmoothMeanZeroCore A.volume) ∧
      TendstoUniformly v f atTop ∧
      (∀ n x,|v n x|≤2*C) ∧
      ∀ n i,ActualGraphLocalScalarHolderBound (S i) α (2*C) (v n∘e i) := by
  intro v
  let μ := A.volume
  have p : 0<μ.real univ := ENNReal.toReal_pos
    (actualGraph_physical_atlas_open_positive A univ isOpen_univ univ_nonempty).ne'
    (measure_ne_top _ _)
  have bnd (n : ℕ) (x y : B) : dist (u n x) (u n y)≤2*C := by
    rw [Real.dist_eq]
    exact (abs_sub (u n x) (u n y)).trans (by linarith only [uB n x,uB n y])
  let q (n : ℕ) : B→ᵇℝ :=
    BoundedContinuousFunction.mkOfBound ⟨u n,(uS n).continuous⟩ (2*C) (bnd n)
  have QR (n : ℕ) (x : B) : q n x=u n x := rfl
  have Qb (n : ℕ) : ‖q n‖≤C := (BoundedContinuousFunction.norm_le C₀).mpr
    (fun x=>by simpa only [Real.norm_eq_abs,QR] using uB n x)
  let m := fun n=>(∫ x,u n x ∂μ)/μ.real univ
  have M (n : ℕ) : |m n|≤C :=
    (actualFilling_same_physical_mean_is_sup_contraction μ p (q n)).trans (Qb n)
  have vB (n : ℕ) (x : B) : |v n x|≤2*C := by
    change |u n x-m n|≤2*C
    exact (abs_sub _ _).trans (by linarith only [uB n x,M n])
  refine ⟨fun n=>actualFilling_smooth_normalized_test_in_true_core A (u n) (uS n),?_,vB,?_⟩
  · rw [Metric.tendstoUniformly_iff]
    intro ε ε₀
    filter_upwards [Metric.tendstoUniformly_iff.mp U (ε/3) (by positivity)] with n hn x
    have b (y : B) : |q n y-f y|≤ε/3 := by
      rw [QR,abs_sub_comm]
      simpa only [Real.dist_eq] using (hn y).le
    have Y := actualFilling_smooth_approximate_load_same_mean_uniform_double_price μ p f (q n) fZ (ε/3) b x
    rw [Real.dist_eq,abs_sub_comm]
    exact Y.trans_lt (by linarith only [ε₀])
  · intro n i
    refine ⟨fun x _=>vB n (e i x),?_⟩
    intro x xS y yS
    change |v n (e i x)-v n (e i y)|≤_
    rw [actualFilling_subtracting_true_physical_mean_keeps_written_Holder_seminorm μ (u n) (e i) x y]
    exact ((uh n i).2 x xS y yS).trans
      (mul_le_mul_of_nonneg_right (by linarith only [C₀]) (Real.rpow_nonneg (norm_nonneg _) _))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_same_Holder_load_approximants_after_true_physical_mean