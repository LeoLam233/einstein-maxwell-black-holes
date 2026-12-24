import TOD2_WEDGE_ORIGINAL_ACTUAL_TWO_AXIS_GRAPHS_R2
import Mathlib.Tactic.FieldSimp
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Quantitative slope of the same implicit boundary root, in a chart
using the fixed projection axis. The derivative in the coordinate
axis direction is the actual inward pressure, not a normalized
auxiliary defining function. -/
theorem other_end_actual_original_axis_root_has_same_slope
    (D : Y × ℝ → ℝ) (p : Y) (z : ℝ)
    (hD : D (p,z) = 0) (hc : ContDiffAt ℝ ∞ D (p,z))
    (hP : 0 < fderiv ℝ D (p,z) (0,1)) :
    ∃ b : Y → ℝ, b p = z ∧ ContDiffAt ℝ ∞ b p ∧
      (∀ᶠ y in 𝓝 p, D (y,b y) = 0) ∧
      ∀ w : Y, fderiv ℝ b p w = -fderiv ℝ D (p,z) (w,0) /
        fderiv ℝ D (p,z) (0,1) := by
  obtain ⟨b,hb,hBc,hZero⟩ :=
    WedgeEdge.original_axis_zero_is_produced_implicitly D p z hD hc hP.ne'
  refine ⟨b,hb,hBc,hZero,?_⟩
  let J := fun x : Y => (x,b x)
  have hJ : HasFDerivAt J ((ContinuousLinearMap.id ℝ Y).prod (fderiv ℝ b p)) p :=
    (hasFDerivAt_id p).prodMk (hBc.differentiableAt (by simp)).hasFDerivAt
  have hD' : HasFDerivAt D (fderiv ℝ D (p,z)) (J p) := by
    change HasFDerivAt D (fderiv ℝ D (p,z)) (p,b p)
    rw [hb]
    exact (hc.differentiableAt (by simp)).hasFDerivAt
  have h0 : HasFDerivAt (D ∘ J) (0 : Y →L[ℝ] ℝ) p :=
    (hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) p).congr_of_eventuallyEq hZero
  have he := (hD'.comp p hJ).unique h0
  intro w
  have hEq := congrArg (fun A : Y →L[ℝ] ℝ => A w) he
  change fderiv ℝ D (p,z) (w,fderiv ℝ b p w) = 0 at hEq
  have hCoord : (w,fderiv ℝ b p w) = (w,0) + (fderiv ℝ b p w) • ((0,1) : Y × ℝ) := by simp
  rw [hCoord,map_add,map_smul,smul_eq_mul] at hEq
  apply (eq_div_iff hP.ne').mpr
  linarith

end
end EMClassification
#print axioms EMClassification.other_end_actual_original_axis_root_has_same_slope



