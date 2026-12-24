import C30RSeatHorizontalRankDivergence
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}


/-- The canonical native representative using the SAME graph clock
d(t-w); its spatial rows are -lambda L g(T,e_i) -(1-L)w_i.
This is the section-dependent global rank representative, not a
global electrovac primitive. -/
def c30rCanonicalHeightGauge (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (w:SpaceModel→ℝ) (z:SpaceTimeModel):V4:=
  let L:=c30rSourceL D Q p s z
  Fin.cases (1-c30rOriginalActiveD D Q p s z)
    (fun i=> -c30rSourceLambda s*L*(c30rSourceMetric D p z 0 i.succ)-(1-L)*c30rHeightSlope w z i)

theorem c30rCanonicalHeightGaugeJets (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (w:SpaceModel→ℝ) (z:SpaceTimeModel)
    (hz:c30rInsideSource H p z) (hf:c30rOriginalF H (c30rSourceRoom D p z)<1)
    (dd:DifferentiableAt ℝ (fderiv ℝ w) (c30rSpatialProjection z)):
    let v:=c30rCanonicalHeightGauge D Q p s w
    (∀x,v x 0=1-c30rOriginalActiveD D Q p s x) ∧ (∀i,DifferentiableAt ℝ (fun y=>v y i) z) ∧
      ∀t:ℝ,v (normChartLine z (eAxis 0) t)=v z := by
  intro v
  have g:DifferentiableAt ℝ (c30rSourceMetric D p) z:=(c30rOldDataDifferentiable D Q p z hz).fst
  have l:DifferentiableAt ℝ (c30rSourceL D Q p s) z:=c30rGlobalLInTrueRoomDifferentiable D Q p s hs z hz hf
  have d:=c30rActiveDJet D Q p s z hz
  have f:=differentiableAt_pi.mp (c30rPhysicalHeightHessianJet w z dd).1
  refine ⟨fun _=>rfl,?_,?_⟩
  · intro i;refine Fin.cases ?_ (fun j=>?_) i
    · exact (differentiableAt_const (1:ℝ)).sub d
    · exact (((l.const_mul (-c30rSourceLambda s)).mul (differentiableAt_pi.mp (differentiableAt_pi.mp g 0) j.succ)).sub
        (((differentiableAt_const (1:ℝ)).sub l).mul (f j)))
  · intro t;funext i
    change c30rCanonicalHeightGauge D Q p s w (z+t • eAxis 0) i=c30rCanonicalHeightGauge D Q p s w z i
    unfold c30rCanonicalHeightGauge
    rw [c30rActiveDFlow D Q p s z hz t,c30rSourceMetricFlow D p z hz t,(c30rTrueSourceScalarFlow D Q p z hz t s).1,c30rHeightSlopeIsStationary w z t]

theorem c30rTrueOriginalHeightCanonicalDivergence
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H) (p:C30RBase H)
    (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (w:SpaceModel→ℝ) (z:SpaceTimeModel)
    (hz:c30rInsideSource H p z) (hf:c30rOriginalF H (c30rSourceRoom D p z)<1)
    (dd:DifferentiableAt ℝ (fderiv ℝ w) (c30rSpatialProjection z))
    (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) z):
    let v:=c30rCanonicalHeightGauge D Q p s w
    let A:=c30rSourceRankField D Q p s v
    let G:=c30rGSharpFromOriginal D Q p s
    let n:=c30rTrueRankedNormal D Q p s v (c30rHeightSlope w)
    c30rSourceL D Q p s z^(1/3:ℝ)*chartVectorDivergence A n z=chartVectorDivergence G (stationaryGraphNormalCoord G (c30rHeightSlope w)) z := by
  intro v A G n
  obtain ⟨norm,vd,vt⟩:=c30rCanonicalHeightGaugeJets D Q p s hs w z hz hf dd
  exact c30rOriginalRankDivergenceEqualsSharp D Q p s hs w z hz hf dd hp v (Eventually.of_forall norm) vd (Eventually.of_forall vt)

#print axioms c30rTrueOriginalHeightCanonicalDivergence
end
end EMClassification.Tod4
