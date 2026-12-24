import MODEL_FOUNDATION_R3
import TOD2_NORM_RADIAL_FINAL_POSITIVE_R2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Fundamental test readout for the physical null-conormal density.
The compact bump probes the strict sign on one small graph-base
ball and sees both possible signs. -/
theorem horizon_graph_density_zero_of_tests
    {U : Set SpaceModel} (hU : IsOpen U) {f : SpaceModel → ℝ}
    (hf : Continuous f)
    (hNull : ∀ ψ : SpaceModel → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U → (∫ x, f x*ψ x ∂(volume : Measure SpaceModel)) = 0) :
    ∀ x ∈ U, f x = 0 := by
  have hForbidden (g : SpaceModel → ℝ) (hg : Continuous g)
      (hN : ∀ ψ : SpaceModel → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ U → (∫ x, g x*ψ x ∂(volume : Measure SpaceModel)) = 0)
      {x : SpaceModel} (hx : x ∈ U) (hp : 0 < g x) : False := by
    let O := U ∩ {y | 0 < g y}
    have hO : IsOpen O := hU.inter (isOpen_lt continuous_const hg)
    have hxO : x ∈ O := ⟨hx,hp⟩
    obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hxO)
    let ψ : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
    have hSupp : tsupport (ψ : SpaceModel → ℝ) ⊆ O := by
      rw [ψ.tsupport_eq]
      apply (closedBall_subset_ball (by dsimp [ψ]; linarith)).trans hBall
    have hfK : HasCompactSupport (fun y => g y*ψ y) := ψ.hasCompactSupport.mul_left
    have hInt : Integrable (fun y => g y*ψ y) (volume : Measure SpaceModel) := (hg.mul ψ.continuous).integrable_of_hasCompactSupport hfK
    have hPos := integral_pos_of_integrable_nonneg_nonzero (x:=x) (hg.mul ψ.continuous) hInt
      (fun y => by
        change 0 ≤ g y * ψ y
        by_cases hy : ψ y = 0
        · rw [hy,mul_zero]
        · exact mul_nonneg (hSupp (subset_tsupport _ hy)).2.le (ψ.nonneg))
      (mul_ne_zero hp.ne' (by have h := ψ.one_of_mem_closedBall (mem_closedBall_self (by dsimp [ψ]; positivity)); rw [h]; norm_num))
    change 0 < (∫ y, g y * ψ y ∂(volume : Measure SpaceModel)) at hPos
    rw [hN ψ ψ.contDiff ψ.hasCompactSupport (hSupp.trans inter_subset_left)] at hPos
    exact (lt_irrefl _) hPos
  intro x hx
  have hn : ¬ 0 < f x := hForbidden f hf hNull hx
  have hn' : ¬ f x < 0 := by
    intro hh
    apply hForbidden (-f) hf.neg _ hx (neg_pos.mpr hh)
    intro ψ hψ hK hS
    change (∫ y, -(f y)*ψ y ∂(volume : Measure SpaceModel)) = 0
    simp only [neg_mul,integral_neg,hNull ψ hψ hK hS,neg_zero]
  exact le_antisymm (le_of_not_gt hn) (le_of_not_gt hn')

end
end EMClassification
#print axioms EMClassification.horizon_graph_density_zero_of_tests

