import C30RSeatHorizontalInducedVolume
import C30RSeatHorizontalNativeShift
import C30RSeatHorizontalTrueC2
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}

def c30rPulledSpatialFlux (G:Cov2) (w:SpaceModel→ℝ) (i:Ix3) (b:SpaceModel):ℝ:=
  stationaryGraphSpatialFlux G (c30rHeightSlope w) (c30rHeightPoint w b) i

/-- Four-dimensional divergence of the genuine normal of the given
height equals the derivative on the genuine three-dimensional graph of
its own spatial rows. The difference between varying and fixed height is
computed, not dropped: its temporal derivative vanishes by stationarity.
The original metric jets and all inverse jets are proved in this room. -/
theorem c30rTrueFourDivergenceIsOwnGraphFlux
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (w:SpaceModel→ℝ) (b:SpaceModel)
    (wd:DifferentiableAt ℝ w b) (dd:DifferentiableAt ℝ (fderiv ℝ w) b)
    (hz:c30rInsideSource H p (c30rHeightPoint w b)) (hf:c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1)
    (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) (c30rHeightPoint w b)) :
    let G:=c30rGSharpFromOriginal D Q p s
    let z:=c30rHeightPoint w b
    (∀ i,DifferentiableAt ℝ (c30rPulledSpatialFlux G w i) b) ∧
    chartVectorDivergence G (stationaryGraphNormalCoord G (c30rHeightSlope w)) z=
      (∑ i,fderiv ℝ (c30rPulledSpatialFlux G w i) b (endUnitAxis i))/chartVolumeDensity G z := by
  intro G z
  let f:=c30rHeightSlope w
  let F:=fun i:Ix3=>fun y=>stationaryGraphSpatialFlux G f y i
  have gm:DifferentiableAt ℝ G z:=(c30rRealParameterFderivFormula D Q p z hz hf s hs).1
  have gd:MetricJetAt G z:=fun i j=>differentiableAt_pi.mp (differentiableAt_pi.mp gm i) j
  have neg:=(c30rTrueSharpChartNegativeDet D Q p s hs f z hz hf hp)
  have ins:MetricJetAt (fun y=>(G y)⁻¹) z:=nullArea_chartMetric_inverse_differentiableAt G gd neg.ne
  have bd:c30rSpatialProjection z=b:=c30rHeightPoint_spatial w b
  have fd:DifferentiableAt ℝ f z:=(c30rPhysicalHeightHessianJet w z (bd.symm ▸ dd)).1
  have smooth (i:Ix3):DifferentiableAt ℝ (F i) z:=(chartVolume_differentiable G z gd neg).mul
    (stationaryGraphNormalCoord_differentiable G f z ins (differentiableAt_pi.mp fd) hp i.succ)
  have st:∀ᶠ t:ℝ in 𝓝 0,G (normChartLine z (eAxis 0) t)=G z ∧ f (normChartLine z (eAxis 0) t)=f z:=
    Eventually.of_forall (fun t=>⟨(c30rTrueSourceScalarFlow D Q p z hz t s).2,c30rHeightSlopeIsStationary w z t⟩)
  have nil (i:Ix3):fderiv ℝ (F i) z (eAxis 0)=0:=by
    have eq:(F i)∘normChartLine z (eAxis 0)=ᶠ[𝓝 (0:ℝ)]fun _=>(F i) z:=by
      filter_upwards [st] with t ht
      dsimp only [Function.comp_apply,F,stationaryGraphSpatialFlux,chartVolumeDensity,stationaryGraphNormalCoord,stationaryGraphPressure]
      rw [ht.1,ht.2]
    exact (norm_chart_line_differentiates (F i) (eAxis 0) (smooth i)).unique (((hasDerivAt_const (0:ℝ) ((F i) z))).congr_of_eventuallyEq eq)
  have up:HasFDerivAt (c30rHeightPoint w) _ b:=actualAxisRepack.symm.toContinuousLinearMap.hasFDerivAt.comp b (wd.hasFDerivAt.prodMk (hasFDerivAt_id b))
  have p₁ (i:Ix3):fderiv ℝ (c30rPulledSpatialFlux G w i) b (endUnitAxis i)=chartPartial (F i) z i.succ:=by
    have h:=((smooth i).hasFDerivAt.comp b up.differentiableAt.hasFDerivAt).fderiv
    change fderiv ℝ (F i∘c30rHeightPoint w) b (endUnitAxis i)=_
    rw [h]
    change fderiv ℝ (F i) z (fderiv ℝ (c30rHeightPoint w) b (endUnitAxis i))=fderiv ℝ (F i) z (eAxis i.succ)
    rw [c30rTrueTangentColumnOfHeight w b wd i,c30rGraphTangentColumn,map_add,map_smul,nil,smul_zero,add_zero]
  refine ⟨?_,?_⟩
  · intro i
    change DifferentiableAt ℝ ((F i) ∘ c30rHeightPoint w) b
    exact (smooth i).comp b up.differentiableAt
  have curv:=stationaryGraphMeanCurvature_reads_actual_spatialDiv G f z gd (c30rPhysicalSharp_symmetric D Q p s z) neg ins
    (differentiableAt_pi.mp fd) hp st
  rw [curv]
  simp only [p₁];rfl

#print axioms c30rTrueFourDivergenceIsOwnGraphFlux
end
end EMClassification.Tod4
