import C30RSeatHorizontalRankDivergence
import C30RSeatHorizontalAmbientShape
import C30RSeatHorizontalRankFrame
import C30RSeatHorizontalRegularRoom
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



theorem c30rActualRankFieldAndNormalJets
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H) (p:C30RBase H)
    (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (w:SpaceModel→ℝ) (z:SpaceTimeModel)
    (hz:c30rInsideSource H p z) (hf:c30rOriginalF H (c30rSourceRoom D p z)<1)
    (dd:DifferentiableAt ℝ (fderiv ℝ w) (c30rSpatialProjection z))
    (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) z)
    (v:SpaceTimeModel→V4) (norm:∀ᶠ x in 𝓝 z,v x 0=1-c30rOriginalActiveD D Q p s x)
    (vd:∀i,DifferentiableAt ℝ (fun y=>v y i) z) :
    let A:=c30rSourceRankField D Q p s v
    let n:=c30rTrueRankedNormal D Q p s v (c30rHeightSlope w)
    MetricJetAt A z ∧ (A z).det<0 ∧ (∀x,(A x).transpose=A x) ∧ DifferentiableAt ℝ n z ∧
    ∀ᶠ x in 𝓝 z,chartB A x (n x) (n x)= -1 := by
  intro A n
  let G:=c30rGSharpFromOriginal D Q p s
  let f:=c30rHeightSlope w
  let g:=c30rSourceMetric D p
  let L:=c30rSourceL D Q p s
  let δ:=c30rOriginalActiveD D Q p s
  have gd:DifferentiableAt ℝ g z:=(c30rOldDataDifferentiable D Q p z hz).fst
  have gj:MetricJetAt g z:=fun i j=>differentiableAt_pi.mp (differentiableAt_pi.mp gd i) j
  have ls:DifferentiableAt ℝ L z:=c30rGlobalLInTrueRoomDifferentiable D Q p s hs z hz hf
  have lp:0<L z:=c30rTrueGlobalLPositive Q s hs _ hf
  have D0:=c30rPhysicalDenominator_interval_floor Q s hs.1 hs.2 _ (c30rPhysicalEndpoint_pos_of_Killing_norm_lt_one Q _ hf)
  have δ0:δ z≠0:=((sq_pos_of_pos D0.1).trans_le D0.2.2.1).ne'
  have gd':DifferentiableAt ℝ G z:=(c30rRealParameterFderivFormula D Q p z hz hf s hs).1
  have Gj:MetricJetAt G z:=fun i j=>differentiableAt_pi.mp (differentiableAt_pi.mp gd' i) j
  have gn:(G z).det<0:=c30rTrueSharpChartNegativeDet D Q p s hs f z hz hf hp
  have iv:=nullArea_chartMetric_inverse_differentiableAt G Gj gn.ne
  have df:DifferentiableAt ℝ f z:=(c30rPhysicalHeightHessianJet w z dd).1
  have jet:MetricJetAt A z:=c30rGaugeRankJetAt g v δ z gj vd (c30rActiveDJet D Q p s z hz) δ0
  have vol:=(c30rTrueSourceFourVolumeAfterRank D Q p s hs v z hz hf norm.self_of_nhds).1
  have an:(A z).det<0:=vol.trans_lt (mul_neg_of_pos_of_neg (sq_pos_of_pos (Real.rpow_pos_of_pos lp _)) gn)
  have nd:DifferentiableAt ℝ n z:=c30rAllNativeVectorJets n z (fun i=>c30rSharpLiftComponentsDifferentiable g G f L v s z gj iv (differentiableAt_pi.mp df) hp ls lp vd i)
  have chamber:=c30rWholeOriginalChamberNear D Q p z hz hf
  have pp:∀ᶠ x in 𝓝 z,0<stationaryGraphPressure G f x:=(c30rTrueSharpGraphPressureContinuousAt G f z Gj df hp).eventually (Ioi_mem_nhds hp)
  refine ⟨jet,an,fun x=>c30rGaugeRankSym _ _ _ (c30rSourceMetricSym D p x),nd,?_⟩
  filter_upwards [chamber,pp,norm] with x c a t
  exact c30rMeasuredRankNormalUnitAt D Q p s hs v f x c.1 c.2 t a

/-- Exact equality between the physical horizontal Levi-Civita
shape-trace and the four-dimensional sharp normal divergence on a
true C² graph, in the SAME measured original stationary gauge. -/
theorem c30rActualSharpDivergenceIsTrueHorizontalCurvature
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H) (p:C30RBase H)
    (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (w:SpaceModel→ℝ) (b:SpaceModel) (wd:ContDiffAt ℝ 2 w b)
    (hz:c30rInsideSource H p (c30rHeightPoint w b)) (hf:c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1)
    (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) (c30rHeightPoint w b))
    (v:SpaceTimeModel→V4) (norm:∀ᶠ x in 𝓝 (c30rHeightPoint w b),v x 0=1-c30rOriginalActiveD D Q p s x)
    (vd:∀i,DifferentiableAt ℝ (fun y=>v y i) (c30rHeightPoint w b))
    (vt:∀ᶠ t:ℝ in 𝓝 0,v (normChartLine (c30rHeightPoint w b) (eAxis 0) t)=v (c30rHeightPoint w b)):
    let z:=c30rHeightPoint w b
    let A:=c30rSourceRankField D Q p s v
    let n:=c30rTrueRankedNormal D Q p s v (c30rHeightSlope w)
    let E:=c30rNativeHorizontalGraphColumn D Q p s v w z
    let h:=c30rTrueInducedHorizontalGram D Q p s w b
    let S:=c30rLeviCivitaShape A n z E
    chartVectorDivergence A n z=Matrix.trace (h⁻¹*S) ∧
      (c30rTrueSharpGraphEquation (c30rGSharpFromOriginal D Q p s) w b ↔ Matrix.trace (h⁻¹*S)=0) := by
  intro z A n E h S
  have spa:c30rSpatialProjection z=b:=c30rHeightPoint_spatial w b
  have dd:DifferentiableAt ℝ (fderiv ℝ w) (c30rSpatialProjection z):=spa.symm ▸ (wd.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  obtain ⟨jet,an,sy,nd,un⟩:=c30rActualRankFieldAndNormalJets D Q p s hs w z hz hf dd hp v norm vd
  obtain ⟨perp,pair,inv⟩:=c30rMeasuredRankTrueHorizontalFrame D Q p s hs v w b (wd.differentiableAt (by norm_num)) hz hf norm.self_of_nhds hp
  have geom:chartVectorDivergence A n z=(h⁻¹*S).trace:=c30rNativeAmbientDivergenceIsHorizontalShapeTrace A n z E h jet an.ne sy nd un perp pair inv
  have div:=c30rOriginalRankDivergenceEqualsSharp D Q p s hs w z hz hf dd hp v norm vd vt
  have lp:0<c30rSourceL D Q p s z:=c30rTrueGlobalLPositive Q s hs _ hf
  refine ⟨geom,?_⟩
  change chartVectorDivergence _ _ z=0 ↔ _
  rw [←div,geom,mul_eq_zero]
  simp only [(Real.rpow_pos_of_pos lp (1/3:ℝ)).ne',false_or]

#print axioms c30rActualSharpDivergenceIsTrueHorizontalCurvature
end
end EMClassification.Tod4
