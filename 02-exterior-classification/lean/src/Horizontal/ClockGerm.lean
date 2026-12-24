import C30RSeatHorizontalTrueKillingLapse
import C30RSeatHorizontalGraphGaugeJets
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



theorem c30rActualRankAndNormalAgreeAtSameOrbitEvents
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H) (p:C30RBase H) (s:ℝ)
    (v:SpaceTimeModel→V4) (w:SpaceModel→ℝ) (z:SpaceTimeModel) (hz:c30rInsideSource H p z) (t:ℝ)
    (vv:v (z+t • eAxis 0)=v z):
    let A:=c30rSourceRankField D Q p s v
    let n:=c30rTrueRankedNormal D Q p s v (c30rHeightSlope w)
    A (z+t • eAxis 0)=A z ∧ n (z+t • eAxis 0)=n z := by
  intro A n
  let g:=c30rSourceMetric D p
  let G:=c30rGSharpFromOriginal D Q p s
  let f:=c30rHeightSlope w
  let d:=c30rOriginalActiveD D Q p s
  let L:=c30rSourceL D Q p s
  let ν:=stationaryGraphNormalCoord G f
  let z':=z+t • eAxis 0
  change v z'=v z at vv
  have og:g z'=g z:=c30rSourceMetricFlow D p z hz _
  have dd:d z'=d z:=c30rActiveDFlow D Q p s z hz _
  obtain ⟨ls,gs⟩:=c30rTrueSourceScalarFlow D Q p z hz t s
  change L z'=L z at ls
  change G z'=G z at gs
  have sl:f z'=f z:=c30rHeightSlopeIsStationary w z _
  have un:ν z'=ν z:=by unfold ν stationaryGraphNormalCoord stationaryGraphPressure;rw [gs,sl]
  constructor
  · change actualRankMetric (g z') stationTime (v z') (d z')=_;rw [og,dd,vv];rfl
  · change c30rNativeGaugeLift g z' _ (L z') (v z') (L z'^(-(1/3):ℝ) • ν z')=c30rNativeGaugeLift g z _ (L z) (v z) (L z^(-(1/3):ℝ) • ν z)
    rw [ls,vv,un];unfold c30rNativeGaugeLift;simp_rw [chartB_eval];rw [og]

/-- Time translation preserves an ENTIRE germ of the measured metric
and normal, not just a value on the one selected Killing orbit.
Consequently the genuine spatial derivatives may be compared. -/
theorem c30rRealTimedPullbackPreservesTheWholeNormalGerm
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (w:SpaceModel→ℝ) (z:SpaceTimeModel) (hz:c30rInsideSource H p z)
    {q:H.outside} (W:ActualAffinePhysicalBox H q) (l:SpaceTimeModel→V4) (F:SpaceTimeModel→SpaceTimeModel)
    (st:∀i,translationInvariantOn (eAxis 0) (fun x=>l x i) W.dom) (fs:ContDiffAt ℝ 2 F z)
    (time:∀(x:SpaceTimeModel)(t:ℝ),F (x+t • eAxis 0)=F x+t • eAxis 0)
    (inside:∀ᶠ x in 𝓝 z,F x∈W.dom):
    let v:=c30rReadOne F l
    let A:=c30rSourceRankField D Q p s v
    let n:=c30rTrueRankedNormal D Q p s v (c30rHeightSlope w)
    ∀ᶠ t:ℝ in 𝓝 0,∀ᶠ x in 𝓝 z,A (x+t • eAxis 0)=A x ∧ n (x+t • eAxis 0)=n x := by
  intro v A n
  let U:Set SpaceTimeModel:={x|c30rInsideSource H p x ∧ F x∈W.dom ∧ DifferentiableAt ℝ F x}
  have hn:∀ᶠ x in 𝓝 z,c30rInsideSource H p x:=(c30rInsideSourceOpen H p).mem_nhds hz
  have nb:U∈𝓝 z:=hn.and (inside.and ((fs.eventually (by norm_num)).mono (fun _ h=>h.differentiableAt (by norm_num))))
  have mv:Tendsto (fun t:ℝ=>z+t • eAxis 0) (𝓝 0) (𝓝 z):=by
    have ct:Continuous (fun t:ℝ=>z+t • eAxis 0):=continuous_const.add (continuous_id.smul continuous_const)
    have a:Tendsto (fun t:ℝ=>z+t • eAxis 0) (𝓝 0) (𝓝 (z+(0:ℝ) • eAxis 0)):=ct.continuousAt.tendsto;simpa only [zero_smul,add_zero] using a
  filter_upwards [mv.eventually (eventually_eventually_nhds.mpr nb)] with t near
  have ctr:Tendsto (fun x:SpaceTimeModel=>x+t • eAxis 0) (𝓝 z) (𝓝 (z+t • eAxis 0)):=(continuous_id.add continuous_const).continuousAt.tendsto
  filter_upwards [nb,ctr.eventually near] with x hx he
  change c30rInsideSource H p x ∧ F x∈W.dom ∧ DifferentiableAt ℝ F x at hx
  change c30rInsideSource H p (x+t • eAxis 0) ∧ F (x+t • eAxis 0)∈W.dom ∧ DifferentiableAt ℝ F (x+t • eAxis 0) at he
  have vl:l (F (x+t • eAxis 0))=l (F x):=by
    rw [time];funext i;exact st i t _ hx.2.1 ((time x t) ▸ he.2.1)
  have j:=c30rTimeAffineJet F time x t hx.2.2 he.2.2
  apply c30rActualRankAndNormalAgreeAtSameOrbitEvents D Q p s v w x hx.1 t
  funext i;change c30rGaugeOne (l (F (x+t • eAxis 0))) (fderiv ℝ F (x+t • eAxis 0) (eAxis i))=c30rGaugeOne (l (F x)) (fderiv ℝ F x (eAxis i));rw [vl,j]

#print axioms c30rRealTimedPullbackPreservesTheWholeNormalGerm
end
end EMClassification.Tod4

