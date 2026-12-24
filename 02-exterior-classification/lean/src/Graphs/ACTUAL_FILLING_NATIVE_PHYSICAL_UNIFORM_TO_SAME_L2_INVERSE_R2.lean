import TOD4_GRAPH_APPENDIX_ACTUAL_FINITE_UNIFORM_L2
import TOD4_GRAPH_APPENDIX_ACTUAL_L2_TEST_PAIRING_LIMIT_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_WEAK_INVERSE_R10

/-! The true compact physical source approximation converges
in the exact fixed-volume L² space of the original inverse.
Consequently, any independent uniform chart limit must
represent that same variational solution. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open scoped Topology BigOperators ENNReal
noncomputable section

theorem actualFilling_physical_uniform_load_approximants_same_L2
    {B : Type*} [MeasurableSpace B] (μ : Measure B) [IsFiniteMeasure μ]
    (u : ℕ→B→ℝ) (f : B→ℝ) (hu : ∀ n,MemLp (u n) 2 μ) (hf : MemLp f 2 μ)
    (C : ℝ) (C₀ : 0≤C) (uB : ∀ n x,|u n x|≤C) (fB : ∀ x,|f x|≤C)
    (U : TendstoUniformly u f atTop) :
    Tendsto (fun n=>(hu n).toLp (u n)) atTop (𝓝 (hf.toLp f)) := by
  let v : ℕ→Lp ℝ 2 μ := fun n=>(hu n).toLp (u n)
  let q : Lp ℝ 2 μ := hf.toLp f
  have P := actualGraph_finite_restricted_uniformOn_strongL2 (μ:=μ) univ MeasurableSet.univ
    (measure_lt_top μ _) u f (by simpa only [Measure.restrict_univ] using (fun n=>(hu n).aestronglyMeasurable))
    (by simpa only [Measure.restrict_univ] using hf.aestronglyMeasurable) C C₀ U.tendstoUniformlyOn
    (fun n x _=>uB n x) (fun x _=>fB x)
  have lim : Tendsto (fun n=>∫ x,(u n x-f x)^2 ∂μ) atTop (𝓝 0) := by simpa only [Measure.restrict_univ] using P
  have H (n : ℕ) : ‖v n-q‖^2=∫ x,(u n x-f x)^2 ∂μ := by
    rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (v n) q,MemLp.coeFn_toLp (hu n),MemLp.coeFn_toLp hf]
      with x h a b
    change v n x=u n x at a
    change q x=f x at b
    rw [h]
    change inner ℝ (v n x-q x) (v n x-q x)=(u n x-f x)^2
    rw [a,b,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  have hn : Tendsto (fun n=>‖v n-q‖) atTop (𝓝 0) := by
    have L := Real.continuous_sqrt.continuousAt.tendsto.comp lim
    change Tendsto (fun n=>Real.sqrt (∫ x,(u n x-f x)^2 ∂μ)) atTop (𝓝 (Real.sqrt 0)) at L
    have E : (fun n=>Real.sqrt (∫ x,(u n x-f x)^2 ∂μ))=(fun n=>‖v n-q‖) := by
      funext n
      rw [←H n,Real.sqrt_sq (norm_nonneg _)]
    rwa [E,Real.sqrt_zero] at L
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hn

theorem actualFilling_same_continuous_weak_inverse_preserves_limit
    {B E : Type*} [MeasurableSpace B] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure B) [IsFiniteMeasure μ] (T : Lp ℝ 2 μ→L[ℝ]E)
    (u : ℕ→B→ℝ) (f : B→ℝ) (hu : ∀ n,MemLp (u n) 2 μ) (hf : MemLp f 2 μ)
    (C : ℝ) (C₀ : 0≤C) (uB : ∀ n x,|u n x|≤C) (fB : ∀ x,|f x|≤C)
    (U : TendstoUniformly u f atTop) :
    Tendsto (fun n=>T ((hu n).toLp (u n))) atTop (𝓝 (T (hf.toLp f))) :=
  (T.continuous.tendsto _).comp
    (actualFilling_physical_uniform_load_approximants_same_L2 μ u f hu hf C C₀ uB fB U)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_physical_uniform_load_approximants_same_L2
#print axioms EMClassification.Tod4.actualFilling_same_continuous_weak_inverse_preserves_limit