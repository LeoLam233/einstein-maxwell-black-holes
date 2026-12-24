import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import MODEL_FOUNDATION_R3

open Set Filter Function MeasureTheory Metric
open scoped Topology
namespace EMClassification
noncomputable section

def horizonUnitBump : ContDiffBump (0 : SpaceModel) :=
  ⟨1/2,1,by norm_num,by norm_num⟩

def horizonUnitKernel : SpaceModel → ℝ :=
  horizonUnitBump.normed (volume : Measure SpaceModel)

theorem horizonUnitKernel_props :
    HasCompactSupport horizonUnitKernel ∧ (∀ z, 0 ≤ horizonUnitKernel z) ∧
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) horizonUnitKernel ∧ (∫ z : SpaceModel, horizonUnitKernel z) = 1 ∧
    (∀ z, 1 < ‖z‖ → horizonUnitKernel z = 0) := by
  refine ⟨horizonUnitBump.hasCompactSupport_normed,horizonUnitBump.nonneg_normed,
    horizonUnitBump.contDiff_normed,horizonUnitBump.integral_normed,?_⟩
  intro z hz
  by_contra h
  have hm : z ∈ Function.support horizonUnitKernel := h
  change z ∈ Function.support (horizonUnitBump.normed volume) at hm
  rw [horizonUnitBump.support_normed_eq] at hm
  have ht : ‖z‖ < 1 := by simpa only [mem_ball,dist_zero_right,horizonUnitBump] using hm
  exact (not_lt_of_ge hz.le) ht

theorem horizonUnitKernel_fderiv_props (v : SpaceModel) :
    HasCompactSupport (fun z => fderiv ℝ horizonUnitKernel z v) ∧
    ∀ z, fderiv ℝ horizonUnitKernel z v ≠ 0 → ‖z‖ ≤ 1 := by
  refine ⟨horizonUnitKernel_props.1.fderiv_apply ℝ v,?_⟩
  intro z hz
  have hm := tsupport_fderiv_apply_subset ℝ (f:=horizonUnitKernel) v
    (subset_tsupport _ hz)
  change z ∈ tsupport (horizonUnitBump.normed volume) at hm
  rw [horizonUnitBump.tsupport_normed_eq] at hm
  simpa only [mem_closedBall,dist_zero_right,horizonUnitBump] using hm

end
end EMClassification
#print axioms EMClassification.horizonUnitKernel_props
#print axioms EMClassification.horizonUnitKernel_fderiv_props
