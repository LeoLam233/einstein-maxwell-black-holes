import C30RSeatHorizontalRegisteredVolume
import C30RSeatHorizontalPhysicalFrame
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}


def c30rOriginalActiveD (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (z:SpaceTimeModel):ℝ:=actualPhysicalD H Q.a Q.b Q.ψ s (c30rSourceRoom D p z)

def c30rSourceRankField (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (v:SpaceTimeModel→V4):Cov2:=fun z=>
  actualRankMetric (c30rSourceMetric D p z) stationTime (v z) (c30rOriginalActiveD D Q p s z)

theorem c30rTrueSourceFourVolumeAfterRank (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (v:SpaceTimeModel→V4)
    (z:SpaceTimeModel) (hz:c30rInsideSource H p z) (hf:c30rOriginalF H (c30rSourceRoom D p z)<1)
    (normal:v z 0=1-c30rOriginalActiveD D Q p s z):
    let L:=c30rSourceL D Q p s z
    let G:=c30rGSharpFromOriginal D Q p s
    let A:=c30rSourceRankField D Q p s v
    (A z).det=(L^(1/3:ℝ))^2*(G z).det ∧ chartVolumeDensity A z=L^(1/3:ℝ)*chartVolumeDensity G z := by
  intro L G A
  let g:=c30rSourceMetric D p z
  let y:=c30rSourceRoom D p z
  let ell:=c30rSourceLambda s
  let δ:=c30rOriginalActiveD D Q p s z
  have nt:sharpNorm g stationTime=c30rOriginalF H y:=c30rSourceMetricClock D p z hz
  have norm: (∑i,stationTime i*v z i)=1-δ:=by simpa [stationTime,ite_mul] using normal
  have qp:0<sharpQ ell (sharpNorm g stationTime):=by
    rw [nt];exact (sharp_parameters_positive _ _ (c30rLambda_price s hs).1 (c30rLambda_price s hs).2 hf).1
  have ep:=c30rPhysicalEndpoint_pos_of_Killing_norm_lt_one Q y hf
  have proof:=c30rPhysicalDenominator_interval_floor Q s hs.1 hs.2 y ep
  have dp:0<δ:=(sq_pos_of_pos proof.1).trans_le proof.2.2.1
  have r:=c30rRegisteredFourVolumeIsSharpVolume g stationTime (v z) δ ell dp (c30rSourceMetricSym D p z) qp norm
  change (A z).det=((δ/sharpQ ell (sharpNorm g stationTime))^(1/3:ℝ))^2*(horizontalSharpMetric g stationTime ell
    ((δ/sharpQ ell (sharpNorm g stationTime))^(-(2/3):ℝ)*δ)).det ∧ _ at r
  rw [nt] at r
  exact r

/-- The coordinate horizontal representative of a sharp vector in an
arbitrary supported time-gauge. Its vertical coefficient is not thrown
away; its three spatial components have the same exact density. -/
def c30rNativeGaugeLift (g:Cov2) (z:SpaceTimeModel) (ell L:ℝ) (v:V4) (V:SpaceTimeModel):SpaceTimeModel:=
  V+((-ell*L)*(chartB g z (eAxis 0) V)-c30rGaugeOne v V) • eAxis 0

def c30rTrueRankedNormal (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (v:SpaceTimeModel→V4) (f:GraphSlopeField) (z:SpaceTimeModel):SpaceTimeModel:=
  let L:=c30rSourceL D Q p s z
  let ν:=stationaryGraphNormalCoord (c30rGSharpFromOriginal D Q p s) f z
  c30rNativeGaugeLift (c30rSourceMetric D p) z (c30rSourceLambda s) L (v z) (L^(-(1/3):ℝ) • ν)

theorem c30rNativeGaugeLiftSpatial (g:Cov2) (z:SpaceTimeModel) (ell L:ℝ) (v:V4) (V:SpaceTimeModel) (i:Ix3):
    c30rNativeGaugeLift g z ell L v V i.succ=V i.succ:=by
  change V i.succ+_* (if i.succ=0 then 1 else 0)=V i.succ
  simp [Fin.succ_ne_zero]

theorem c30rTrueRankedNormalSpatialCurrent (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (v:SpaceTimeModel→V4) (f:GraphSlopeField)
    (z:SpaceTimeModel) (hz:c30rInsideSource H p z) (hf:c30rOriginalF H (c30rSourceRoom D p z)<1)
    (normal:v z 0=1-c30rOriginalActiveD D Q p s z) (i:Ix3):
    let A:=c30rSourceRankField D Q p s v
    let G:=c30rGSharpFromOriginal D Q p s
    chartVolumeDensity A z * c30rTrueRankedNormal D Q p s v f z i.succ=stationaryGraphSpatialFlux G f z i := by
  intro A G
  let L:=c30rSourceL D Q p s z
  have lp:0<L:=c30rTrueGlobalLPositive Q s hs _ hf
  have vv:= (c30rTrueSourceFourVolumeAfterRank D Q p s hs v z hz hf normal).2
  change chartVolumeDensity A z=L^(1/3:ℝ)*chartVolumeDensity G z at vv
  rw [vv,c30rTrueRankedNormal,c30rNativeGaugeLiftSpatial]
  change (L^(1/3:ℝ)*chartVolumeDensity G z)*(L^(-(1/3):ℝ)*(stationaryGraphNormalCoord G f z) i.succ)=_
  have cc:L^(1/3:ℝ)*L^(-(1/3):ℝ)=1:=by rw [←Real.rpow_add lp];norm_num
  change _=chartVolumeDensity G z*(stationaryGraphNormalCoord G f z) i.succ
  linear_combination (chartVolumeDensity G z*(stationaryGraphNormalCoord G f z) i.succ)*cc

#print axioms c30rTrueRankedNormalSpatialCurrent
end
end EMClassification.Tod4
