import TOD6_OTHER_END_ACTUAL_TWO_MONOTONE_CONSTRAINTS_EXACT_QUADRANT
import Mathlib.Analysis.Calculus.ContDiff.Operations
open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- In the one actual projected room, positive center conormal
derivative gives positive vertical derivatives throughout a smaller
rectangular collar, retaining the original function and axis. -/
theorem other_end_actual_center_pressure_yields_vertical_positive_window
    (D : Y × ℝ → ℝ) (p : Y) (a : ℝ)
    (hD : ContDiffAt ℝ ∞ D (p,a))
    (hDer : ∀ᶠ q in 𝓝 (p,a), DifferentiableAt ℝ D q)
    (hPos : 0 < fderiv ℝ D (p,a) (0,1)) :
    ∃ r > 0, ∀ y ∈ ball p r, ∀ t ∈ Icc (a-r/2) (a+r/2),
      ∃ v > 0, HasDerivAt (fun z => D (y,z)) v t := by
  have hCont : ContinuousAt (fun q => fderiv ℝ D q (0,1)) (p,a) :=
    ((hD.fderiv_right (m:=0) (by simp)).clm_apply contDiffAt_const).continuousAt
  have hP : ∀ᶠ q in 𝓝 (p,a), 0 < fderiv ℝ D q (0,1) := hCont (Ioi_mem_nhds hPos)
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (hDer.and hP)
  refine ⟨r,hr,?_⟩
  intro y hy t ht
  have hq : (y,t) ∈ ball (p,a) r := by
    change max (dist y p) (dist t a) < r
    refine max_lt_iff.mpr ⟨hy, ?_⟩
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [ht.1,ht.2]
  obtain ⟨hd,hp⟩ := hB hq
  refine ⟨fderiv ℝ D (y,t) (0,1),hp,?_⟩
  exact hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))

end
end EMClassification
#print axioms EMClassification.other_end_actual_center_pressure_yields_vertical_positive_window