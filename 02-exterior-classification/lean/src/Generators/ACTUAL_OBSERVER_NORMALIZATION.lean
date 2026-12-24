import TOD6_HORIZON_GENERATOR_NULL_TRANSVERSE_PAST
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

def horizonObserverNormalize (B : ChartBilinear) (K U : SpaceTimeModel) : SpaceTimeModel :=
  (-1 / B K U) • K

theorem horizon_observer_normalized_generator_exact
    (B : ChartBilinear) (K U : SpaceTimeModel) (hS : ∀ v w, B v w = B w v)
    (hK : B K K = 0) (hO : B K U < 0) :
    let L := horizonObserverNormalize B K U
    let lam := -(B U)
    0 < -1/B K U ∧ L ≠ 0 ∧ B L L = 0 ∧ B L U = -1 ∧ lam L = 1 := by
  dsimp only
  have hα : 0 < -1 / B K U := div_pos_of_neg_of_neg (by norm_num) hO
  have hNe : K ≠ 0 := by
    intro hk
    rw [hk,map_zero,zero_apply] at hO
    exact (lt_irrefl (0:ℝ)) hO
  have hL : horizonObserverNormalize B K U ≠ 0 := smul_ne_zero hα.ne' hNe
  have hc : B (horizonObserverNormalize B K U) U = -1 := by
    unfold horizonObserverNormalize
    rw [map_smul,smul_apply,smul_eq_mul,div_mul_cancel₀ _ hO.ne]
  refine ⟨hα,hL,?_,hc,?_⟩
  · unfold horizonObserverNormalize
    simp only [map_smul,smul_apply,smul_eq_mul,hK,mul_zero]
  · rw [neg_apply,hS U,hc,neg_neg]

theorem horizon_observer_normalized_generator_regular
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {B : X → ChartBilinear} {K U : X → SpaceTimeModel} {x : X} {n : WithTop ENat}
    (hB : ContDiffAt ℝ n B x) (hK : ContDiffAt ℝ n K x) (hU : ContDiffAt ℝ n U x)
    (hO : B x (K x) (U x) ≠ 0) :
    ContDiffAt ℝ n (fun y => horizonObserverNormalize (B y) (K y) (U y)) x :=
  (contDiffAt_const.div ((hB.clm_apply hK).clm_apply hU) hO).smul hK

end
end EMClassification
#print axioms EMClassification.horizon_observer_normalized_generator_exact
#print axioms EMClassification.horizon_observer_normalized_generator_regular