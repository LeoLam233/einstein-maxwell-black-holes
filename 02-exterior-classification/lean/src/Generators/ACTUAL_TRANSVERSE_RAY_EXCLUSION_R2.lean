import TOD6_HORIZON_GENERATOR_ACTUAL_CUT_CLOSURE_ACHRONAL_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_SPACELIKE_ENDPOINT_TIMELIKE
import TOD6_HORIZON_GENERATOR_ACTUAL_AMBIENT_PUSHUP

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- No transverse null ray between the original edge and the same exterior
slice: the perturbed short segment has actual timelike orientation, and the
remaining actual causal link absorbs this strict chronology. -/
theorem ClassificationInput.horizon_generator_actual_transverse_ray_contradiction
    (H : ClassificationInput (M:=M) (S:=S)) (p edge : M)
    (he : edge ∈ closure (range H.cut.inclusion)) (heb : edge ∉ H.outside)
    {O : Set SpaceTimeModel} (ho : O ⊆ (extChartAt STModel p).target)
    {z : SpaceTimeModel} {A : ActualChartIVP (coordTensor H.g p) O z}
    (B : ActualNormalBox A) (C : ChartCone (coordTensor H.g p) O (writtenTime H.timeDirection p))
    {x : SpaceTimeModel} (hx : x ∈ ball z B.r) (c : ℝ → SpaceTimeModel) (v : SpaceTimeModel)
    (hc : HasDerivAt c v 0) (hy : c 0 ∈ ball z B.r)
    (hNull : B.world x (c 0) = 0)
    (hTrans : chartB (coordTensor H.g p) (c 0) (B.tip x (c 0)) v ≠ 0)
    (hCont : ContinuousAt (writtenTime H.timeDirection p) (c 0))
    (hOrient : chartB (coordTensor H.g p) (c 0) (B.tip x (c 0)) (writtenTime H.timeDirection p (c 0)) < 0)
    {U : Set ℝ} (hU : U ∈ 𝓝 (0:ℝ))
    (hCut : ∀ s ∈ U, (extChartAt STModel p).symm (c s) ∈
      range H.cut.inclusion ∩ H.outside)
    (hLink : CausalReach H.g H.timeDirection edge ((extChartAt STModel p).symm x)) :
    False := by
  obtain ⟨s,hs,hm⟩ := horizon_generator_actual_spacelike_endpoint_yields_timelike
    H.g H.timeDirection p ho B C hx c v hc hy hNull hTrans hCont hOrient hU
  have hIn := hCut s hs
  have hne : edge ≠ (extChartAt STModel p).symm (c s) := by
    intro h
    apply heb
    rw [h]
    exact hIn.2
  exact H.actual_original_cut_closure_achronal he (subset_closure hIn.1) hne
    ((actual_ambient_causal_absorbs_strict H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction hLink).2 _ (Relation.TransGen.single hm))

end
end EMClassification
#print axioms EMClassification.ClassificationInput.horizon_generator_actual_transverse_ray_contradiction