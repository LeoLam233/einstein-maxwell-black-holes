import GEODESIC_ACTUAL_NORMAL_WORLD_R4
import TOD6_HORIZON_GENERATOR_NEGATIVE_SEPARATION

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

namespace ActualNormalBox
variable {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}
  {A : ActualChartIVP G O z} (B : ActualNormalBox A)

theorem horizon_generator_actual_normal_negative_with_orientation
    (hG : RegularSpray G O) (hg : RegularWrittenMetric G O)
    {x : SpaceTimeModel} (hx : x ∈ ball z B.r)
    (c : ℝ → SpaceTimeModel) (v : SpaceTimeModel) (hc : HasDerivAt c v 0)
    (hy : c 0 ∈ ball z B.r) (hNull : B.world x (c 0) = 0)
    (hTrans : chartB G (c 0) (B.tip x (c 0)) v ≠ 0)
    (T : SpaceTimeModel → SpaceTimeModel) (hT : ContinuousAt T (c 0))
    (hOrient : chartB G (c 0) (B.tip x (c 0)) (T (c 0)) < 0)
    {U : Set ℝ} (hU : U ∈ 𝓝 (0:ℝ)) :
    ∃ s ∈ U, c s ∈ ball z B.r ∧ B.world x (c s) < 0 ∧
      chartB G (c s) (B.tip x (c s)) (T (c s)) < 0 := by
  have hD := B.world_jet hG hg hx hy hc
  have hcN : Tendsto c (𝓝 0) (𝓝 (c 0)) := hc.continuousAt.tendsto
  have hP : Tendsto (fun s => (x,c s)) (𝓝 0) (𝓝 (x,c 0)) :=
    (continuousAt_const.prodMk hc.continuousAt).tendsto
  have hTip := (B.tip_continuous hx hy).tendsto.comp hP
  have hOrientN := chartB_tendsto ((hg _ (B.point_mem hy)).1) hcN hTip (hT.tendsto.comp hcN)
  have hOn : {s | chartB G (c s) (B.tip x (c s)) (T (c s)) < 0} ∈ 𝓝 (0:ℝ) :=
    hOrientN.eventually (Iio_mem_nhds hOrient)
  have hBall : c ⁻¹' ball z B.r ∈ 𝓝 (0:ℝ) := hcN.eventually (isOpen_ball.mem_nhds hy)
  obtain ⟨s,hs,hNeg⟩ := horizon_generator_negative_separation_near_null
    (fun s => B.world x (c s)) _ hNull hD (mul_ne_zero (by norm_num) hTrans)
    (inter_mem hU (inter_mem hBall hOn))
  exact ⟨s,hs.1,hs.2.1,hNeg,hs.2.2⟩

end ActualNormalBox
end
end EMClassification
#print axioms EMClassification.ActualNormalBox.horizon_generator_actual_normal_negative_with_orientation
