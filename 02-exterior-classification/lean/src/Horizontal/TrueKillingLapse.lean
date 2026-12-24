import C30RSeatHorizontalFirstJetSkew
import C30RSeatHorizontalRegisteredLapse
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



theorem c30rTrueFieldsStationaryAlongTheMeasuredClock (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (v:SpaceTimeModel→V4) (w:SpaceModel→ℝ) (z:SpaceTimeModel) (hz:c30rInsideSource H p z)
    (vt:∀ᶠ t:ℝ in 𝓝 0,v (normChartLine z (eAxis 0) t)=v z):
    let A:=c30rSourceRankField D Q p s v
    let n:=c30rTrueRankedNormal D Q p s v (c30rHeightSlope w)
    let Y:=Real.sqrt (1-s^2) • eAxis 0
    ∀ᶠ t:ℝ in 𝓝 0,A (normChartLine z Y t)=A z ∧ n (normChartLine z Y t)=n z := by
  intro A n Y
  let g:=c30rSourceMetric D p
  let G:=c30rGSharpFromOriginal D Q p s
  let f:=c30rHeightSlope w
  let d:=c30rOriginalActiveD D Q p s
  let L:=c30rSourceL D Q p s
  let ν:=stationaryGraphNormalCoord G f
  let a:=Real.sqrt (1-s^2)
  have mo:Tendsto (fun t:ℝ=>t*a) (𝓝 0) (𝓝 0):=by
    have h:Continuous (fun t:ℝ=>t*a):=continuous_id.mul continuous_const
    have e:Tendsto (fun t:ℝ=>t*a) (𝓝 0) (𝓝 (0*a)):=h.continuousAt.tendsto
    simpa only [zero_mul] using e
  filter_upwards [mo.eventually vt] with t vv
  let z':=z+(t*a) • eAxis 0
  have eq:normChartLine z Y t=z':=by change z+t • (a • eAxis 0)=z+(t*a) • eAxis 0;rw [smul_smul]
  rw [eq]
  have og:g z'=g z:=c30rSourceMetricFlow D p z hz _
  have dd:d z'=d z:=c30rActiveDFlow D Q p s z hz _
  obtain ⟨ls,gs⟩:=c30rTrueSourceScalarFlow D Q p z hz (t*a) s
  change L z'=L z at ls
  change G z'=G z at gs
  have sl:f z'=f z:=c30rHeightSlopeIsStationary w z _
  change v z'=v z at vv
  have un:ν z'=ν z:=by unfold ν stationaryGraphNormalCoord stationaryGraphPressure;rw [gs,sl]
  constructor
  · change actualRankMetric (g z') stationTime (v z') (d z')=_;rw [og,dd,vv];rfl
  · change c30rNativeGaugeLift g z' _ (L z') (v z') (L z'^(-(1/3):ℝ) • ν z')=c30rNativeGaugeLift g z _ (L z) (v z) (L z^(-(1/3):ℝ) • ν z)
    rw [ls,vv,un];unfold c30rNativeGaugeLift;simp_rw [chartB_eval];rw [og]

/-- For the actual stationary clock, the two true covariant Killing
slots cancel and the same normal commutes with it. Both facts use
TIME jets, not a separate Killing record on the transformed metric. -/
theorem c30rWrittenStationaryClockKillsMetricAndCommutesWithNormal (A:Cov2) (n:SpaceTimeModel→SpaceTimeModel) (z Y:SpaceTimeModel)
    (jet:MetricJetAt A z) (det:(A z).det≠0) (sy:∀x,(A x).transpose=A x) (nd:DifferentiableAt ℝ n z)
    (st:∀ᶠ t:ℝ in 𝓝 0,A (normChartLine z Y t)=A z ∧ n (normChartLine z Y t)=n z):
    let DY:=chartCovariantVectorSlot A (fun _=>Y) z
    let Dn:=chartCovariantVectorSlot A n z
    (∀u v,chartB A z (DY u) v+chartB A z u (DY v)=0) ∧ Dn Y=DY (n z) := by
  intro DY Dn
  have sym(u v:SpaceTimeModel):chartGamma A z u v=chartGamma A z v u:=by
    apply chartGamma_symm;intro i j k;rw [show (fun y=>A y i j)=(fun y=>A y j i) from funext (fun y=>congrArg (fun a:R4=>a j i) (sy y))]
  have cy(u v:SpaceTimeModel):chartCovariantVectorSlot A (fun _=>u) z v=chartGamma A z v u:=by simp [chartCovariantVectorSlot_apply]
  constructor
  · intro u v
    have d:=c30rNativeLeviCivitaPairAlong A (fun _=>u) (fun _=>v) z Y jet det sy (differentiableAt_const u) (differentiableAt_const v)
    have eq:(fun t:ℝ=>chartB A (normChartLine z Y t) u v)=ᶠ[𝓝 0]fun _=>chartB A z u v:=by
      filter_upwards [st] with t h;simp_rw [chartB_eval];rw [h.1]
    have a:=d.unique ((hasDerivAt_const (0:ℝ) (chartB A z u v)).congr_of_eventuallyEq eq)
    change chartB A z (chartCovariantVectorSlot A (fun _=>u) z Y) v+chartB A z u (chartCovariantVectorSlot A (fun _=>v) z Y)=0 at a
    change chartB A z (chartCovariantVectorSlot A (fun _=>Y) z u) v+chartB A z u (chartCovariantVectorSlot A (fun _=>Y) z v)=0
    rw [cy,cy,sym u Y,sym v Y];simpa only [cy] using a
  · have eq:n∘normChartLine z Y=ᶠ[𝓝 (0:ℝ)]fun _=>n z:=st.mono (fun _ a=>a.2)
    have dz:HasDerivAt (fun t:ℝ=>z+t • Y) Y 0:=by simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const Y).const_add z
    have dn:HasDerivAt (n∘normChartLine z Y) (fderiv ℝ n z Y) 0:=nd.hasFDerivAt.comp_hasDerivAt_of_eq 0 dz (by simp [normChartLine])
    have df:=dn.unique ((hasDerivAt_const (0:ℝ) (n z)).congr_of_eventuallyEq eq)
    change chartCovariantVectorSlot A n z Y=chartCovariantVectorSlot A (fun _=>Y) z (n z)
    rw [cy,chartCovariantVectorSlot_apply,df,zero_add,sym]
#print axioms c30rWrittenStationaryClockKillsMetricAndCommutesWithNormal
end
end EMClassification.Tod4

