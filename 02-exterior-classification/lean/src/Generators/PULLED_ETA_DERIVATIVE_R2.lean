import TOD6_HORIZON_GENERATOR_ACTUAL_PULLED_ETA_R2
import TOD4_RAYCHAUDHURI_SAME_NORMAL_R4

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
open Tod4
noncomputable section

theorem horizon_generator_pulledEta_differentiable
    (G : Cov2) (j : SpaceModel → SpaceTimeModel) (k : SpaceTimeModel → SpaceTimeModel)
    (x : SpaceModel) (t : SpaceTimeModel)
    (hN : ∀ᶠ y in 𝓝 (j x), MetricConnectionAt G y)
    (hj : ContDiffAt ℝ (1+1) j x) (hk : ContDiffAt ℝ (1+1) k (j x))
    (ht : chartB G (j x) (k (j x)) t ≠ 0) :
    DifferentiableAt ℝ (horizonGeneratorPulledEta G j k t) x := by
  have hM := hN.self_of_nhds
  have dj := hj.differentiableAt (by norm_num)
  have dk := hk.differentiableAt (by norm_num)
  have hA := chartCovariantVectorSlot_differentiable G k (j x) hM hN hk
  have hB := hM.B.differentiableAt (by norm_num)
  have den := (((hB.clm_apply dk).clm_apply (differentiableAt_const t)).comp x dj).inv ht
  have hR : DifferentiableAt ℝ (fun y => (chartB G y).flip t) (j x) := by
    apply (hB.clm_apply (differentiableAt_const t)).congr_of_eventuallyEq
    filter_upwards [hN] with y hy
    ext v
    exact hy.symm v t
  have hJ := (hj.fderiv_right (m:=1) (by simp)).differentiableAt (by norm_num)
  exact den.smul ((((hR.comp x dj).clm_comp (hA.comp x dj)).clm_comp hJ))

end
end EMClassification
#print axioms EMClassification.horizon_generator_pulledEta_differentiable
