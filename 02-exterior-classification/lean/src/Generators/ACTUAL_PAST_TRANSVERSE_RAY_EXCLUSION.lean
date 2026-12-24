import TOD6_HORIZON_GENERATOR_ACTUAL_TRANSVERSE_RAY_EXCLUSION_R2
import TOD6_ACTUAL_TIME_REVERSE_CLASSIFICATION_INPUT_R7

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The actual inward ray from the future sheet is past directed.
Apply the endpoint perturbation in the exact signed-time copy, fixing
the physical metric, the original section, and the coordinate normal
box. The rest of this ray runs in the opposite order in original time. -/
theorem ClassificationInput.horizon_generator_actual_past_transverse_ray_contradiction
    (H : ClassificationInput (M:=M) (S:=S)) (p edge : M)
    (he : edge ∈ closure (range H.cut.inclusion)) (heb : edge ∉ H.outside)
    {O : Set SpaceTimeModel} (ho : O ⊆ (extChartAt STModel p).target)
    {z : SpaceTimeModel} {A : ActualChartIVP (coordTensor H.g p) O z}
    (B : ActualNormalBox A)
    {x : SpaceTimeModel} (hx : x ∈ ball z B.r) (c : ℝ → SpaceTimeModel) (v : SpaceTimeModel)
    (hc : HasDerivAt c v 0) (hy : c 0 ∈ ball z B.r)
    (hNull : B.world x (c 0) = 0)
    (hTrans : chartB (coordTensor H.g p) (c 0) (B.tip x (c 0)) v ≠ 0)
    (hCont : ContinuousAt (writtenTime H.timeDirection p) (c 0))
    (hOrient : 0 < chartB (coordTensor H.g p) (c 0) (B.tip x (c 0))
      (writtenTime H.timeDirection p (c 0)))
    {U : Set ℝ} (hU : U ∈ 𝓝 (0:ℝ))
    (hCut : ∀ s ∈ U, (extChartAt STModel p).symm (c s) ∈
      range H.cut.inclusion ∩ H.outside)
    (hLink : CausalReach H.g H.timeDirection ((extChartAt STModel p).symm x) edge) :
    False := by
  let H' := H.horizonTimeReverse
  have hW : writtenTime H'.timeDirection p = fun x => -writtenTime H.timeDirection p x := by
    funext x
    change (mfderiv STModel STModel (extChartAt STModel p) ((extChartAt STModel p).symm x))
      (-H.timeDirection ((extChartAt STModel p).symm x)) = _
    exact map_neg _ _
  have hĈ := actualChartCone H'.g H'.g_smooth H'.lorentz H'.timeDirection
    H'.direction_continuous H'.timelike_direction p ho
  have hNeg : chartB (coordTensor H'.g p) (c 0) (B.tip x (c 0))
      (writtenTime H'.timeDirection p (c 0)) < 0 := by
    rw [hW]
    exact (map_neg _ _).trans_lt (neg_lt_zero.mpr hOrient)
  have hB' : edge ∉ H'.outside := by simpa only [H',H.horizonTimeReverse_outside] using heb
  have hCut' : ∀ s ∈ U, (extChartAt STModel p).symm (c s) ∈
      range H'.cut.inclusion ∩ H'.outside := by
    intro s hs
    rw [show H'.outside = H.outside from H.horizonTimeReverse_outside]
    exact hCut s hs
  exact H'.horizon_generator_actual_transverse_ray_contradiction p edge he hB' ho B hĈ
    hx c v hc hy hNull hTrans (by rw [hW]; exact hCont.neg) hNeg hU hCut'
      (horizon_actual_causalReach_reverse H.g H.timeDirection hLink)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.horizon_generator_actual_past_transverse_ray_contradiction
