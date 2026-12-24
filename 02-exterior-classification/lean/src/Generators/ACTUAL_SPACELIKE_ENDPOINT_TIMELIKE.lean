import TOD6_HORIZON_GENERATOR_ACTUAL_NORMAL_NEGATIVE_SEPARATION
import GEODESIC_ACTUAL_NORMAL_PHYSICAL_R2

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]

theorem horizon_generator_actual_spacelike_endpoint_yields_timelike
    (g : MetricField M) (V : (x : M) → TVec x) (p : M)
    {O : Set SpaceTimeModel} (ho : O ⊆ (extChartAt STModel p).target)
    {z : SpaceTimeModel} {A : ActualChartIVP (coordTensor g p) O z}
    (B : ActualNormalBox A) (C : ChartCone (coordTensor g p) O (writtenTime V p))
    {x : SpaceTimeModel} (hx : x ∈ ball z B.r) (c : ℝ → SpaceTimeModel) (v : SpaceTimeModel)
    (hc : HasDerivAt c v 0) (hy : c 0 ∈ ball z B.r)
    (hNull : B.world x (c 0) = 0)
    (hTrans : chartB (coordTensor g p) (c 0) (B.tip x (c 0)) v ≠ 0)
    (hCont : ContinuousAt (writtenTime V p) (c 0))
    (hOrient : chartB (coordTensor g p) (c 0) (B.tip x (c 0)) (writtenTime V p (c 0)) < 0)
    {U : Set ℝ} (hU : U ∈ 𝓝 (0:ℝ)) :
    ∃ s ∈ U, TimelikePiece g V ((extChartAt STModel p).symm x) ((extChartAt STModel p).symm (c s)) := by
  obtain ⟨s,hs,hS,hNeg,hOr⟩ := B.horizon_generator_actual_normal_negative_with_orientation
    C.spray C.metric hx c v hc hy hNull hTrans (writtenTime V p) hCont hOrient hU
  have hTip : ChartTimelike (coordTensor g p) (writtenTime V p) (c s) (B.tip x (c s)) :=
    ⟨(B.tip_square C.metric hx hS).trans_lt hNeg,hOr⟩
  exact ⟨s,hs,actualNormal_timelike g V p ho B C hx hS ((B.timelike_tip_iff C hx hS).mp hTip)⟩

end
end EMClassification
#print axioms EMClassification.horizon_generator_actual_spacelike_endpoint_yields_timelike
