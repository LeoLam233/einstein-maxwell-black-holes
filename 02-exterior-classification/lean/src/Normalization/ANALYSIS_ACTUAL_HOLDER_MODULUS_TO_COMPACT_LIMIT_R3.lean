import TOD2_NORM_ANALYSIS_ACTUAL_COMPACT_UNIFORM_FROM_SAME_MODULUS_R2
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Pointwise limits of the same uniformly Hölder jet slots
converge uniformly on each compact ball, in the original norm. -/
namespace EMClassification
open Set Filter Metric
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem norm_actual_common_Holder_modulus
    {X Y:Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (u:ℕ→X→Y) (C α:ℝ) (_C0:0≤C) (α0:0<α)
    (H:∀ n x y,dist (u n x) (u n y)≤C*(dist x y)^α) :
    ∀ ε>0,∃ r>0,∀ x y,dist x y<r→∀n,dist (u n x) (u n y)≤ε := by
  intro ε E
  have N : ContinuousAt (fun r:ℝ=>C*r^α) 0 :=
    continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr α0.le))
  have T : Tendsto (fun r:ℝ=>C*r^α) (𝓝 0) (𝓝 0) := by
    simpa only [Real.zero_rpow α0.ne',mul_zero] using N.tendsto
  obtain ⟨r,r0,R⟩ := Metric.eventually_nhds_iff.1 (T (Iio_mem_nhds E))
  refine ⟨r,r0,?_⟩
  intro x y d n
  have J : dist (dist x y) (0:ℝ)<r := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
    exact d
  exact (H n x y).trans (R J).le

theorem norm_actual_same_Holder_jets_compact_uniform
    {X Y:Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (u:ℕ→X→Y) (v:X→Y) (C α:ℝ) (C0:0≤C) (α0:0<α)
    (L:∀x,Tendsto (fun n=>u n x) atTop (𝓝 (v x)))
    (H:∀ n x y,dist (u n x) (u n y)≤C*(dist x y)^α)
    (S:Set X) (K:IsCompact S) : TendstoUniformlyOn u v atTop S :=
  norm_actual_same_uniform_modulus_compact_limit u v L (norm_actual_common_Holder_modulus u C α C0 α0 H) S K

end
end EMClassification
#print axioms EMClassification.norm_actual_common_Holder_modulus
#print axioms EMClassification.norm_actual_same_Holder_jets_compact_uniform
