import Mathlib.Analysis.ODE.ExistUnique
import TOD6_HORIZON_GENERATOR_ACTUAL_SLICE_HEIGHT_CORRECTION_R2

open Set Filter Metric
open scoped Topology ContDiff
namespace EMClassification

/-- Solve the original lifted slice in its own local height graph:
    the input is the same C¹ height germ furnished by the transverse
    projection, and the uniquely prescribed screen velocity. -/
theorem horizon_actual_screen_ode_local_existence
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (h : ℝ × B → ℝ) (e b : B) (t₀ : ℝ)
    (hh : ContDiffAt ℝ 1 h (t₀,b)) :
    ∃ y : ℝ → ℝ × B, y t₀ = (t₀,b) ∧
      ∃ δ > 0, ∀ t ∈ Ioo (t₀-δ) (t₀+δ),
        HasDerivAt y (1,(-h (y t)) • e) t := by
  let V : ℝ × B → ℝ × B := fun z => (1,(-h z) • e)
  have hV : ContDiffAt ℝ 1 V (t₀,b) :=
    contDiffAt_const.prodMk (hh.neg.smul contDiffAt_const)
  obtain ⟨δ, hδ, ε, hε, hSol⟩ :=
    hV.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt t₀
  obtain ⟨y,hy,hdy⟩ := hSol (t₀,b) (mem_closedBall_self hδ.le)
  exact ⟨y,hy,ε,hε,hdy⟩

end EMClassification
#print axioms EMClassification.horizon_actual_screen_ode_local_existence