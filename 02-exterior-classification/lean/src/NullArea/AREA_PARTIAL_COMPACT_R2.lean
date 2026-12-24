import NULL_AREA_DIVERGENCE_FINITE_PARTITION_R2
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open Set Filter Function MeasureTheory
open scoped Topology ContDiff
namespace EMClassification

/-- The derivative of a compactly supported weighted component
has its support in the same compact set. -/
theorem nullArea_partial_hasCompactSupport {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (W : E → ℝ)
    (hW : HasCompactSupport W) (u : E) :
    HasCompactSupport (fun x => fderiv ℝ W x u) := by
  change IsCompact (closure (support (fun x => fderiv ℝ W x u)))
  apply hW.of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra hn
  have hW₀ : W =ᶠ[𝓝 x] (0 : E → ℝ) :=
    notMem_tsupport_iff_eventuallyEq.mp hn
  have hz : fderiv ℝ W x = 0 :=
    ((hasFDerivAt_const (0:ℝ) x).congr_of_eventuallyEq hW₀).fderiv
  apply hx
  change fderiv ℝ W x u = 0
  rw [hz,zero_apply]

theorem nullArea_partial_integrable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] {W : E → ℝ}
    (hW : ContDiff ℝ 1 W) (hK : HasCompactSupport W) (u : E) :
    Integrable (fun x => fderiv ℝ W x u) μ :=
  ((hW.continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport (μ:=μ)
    (nullArea_partial_hasCompactSupport W hK u)

end EMClassification
#print axioms EMClassification.nullArea_partial_hasCompactSupport
#print axioms EMClassification.nullArea_partial_integrable
