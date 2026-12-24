import C30RSeatHorizontalRegisteredLapse
import C30RSeatHorizontalPhysicalShapeTrace
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



def c30rNativeLiftCLM (g:Cov2)(z:SpaceTimeModel)(l L:ℝ)(v:V4):SpaceTimeModel→L[ℝ]SpaceTimeModel:=
  ContinuousLinearMap.id ℝ SpaceTimeModel+(((-l*L) • chartB g z (eAxis 0))-c30rGaugeOne v).smulRight (eAxis 0)
theorem c30rNativeLiftCLMReads (g:Cov2)(z:SpaceTimeModel)(l L:ℝ)(v:V4)(u:SpaceTimeModel):
    c30rNativeLiftCLM g z l L v u=c30rNativeGaugeLift g z l L v u:=rfl

/-- Actual ADM split of the rescaled original generator into the
measured true normal and the *already physically defined* shift. The
three coefficients are not a fresh decomposition witness. -/
theorem c30rPhysicalGeneratorDecomposesWithTheOriginalHorizontalShift
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (v:SpaceTimeModel→V4) (w:SpaceModel→ℝ) (b:SpaceModel)
    (hz:c30rInsideSource H p (c30rHeightPoint w b)) (hf:c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1)
    (norm:v (c30rHeightPoint w b) 0=1-c30rOriginalActiveD D Q p s (c30rHeightPoint w b))
    (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) (c30rHeightPoint w b)):
    let z:=c30rHeightPoint w b
    let n:=c30rTrueRankedNormal D Q p s v (c30rHeightSlope w) z
    let E:=c30rNativeHorizontalGraphColumn D Q p s v w z
    let N:=c30rOriginalMeasuredGraphLapse D Q p s w b
    let X:=c30rGenuineHorizontalShift D Q p s w b
    Real.sqrt (1-s^2) • eAxis 0=N • n+∑i,X i • E i := by
  intro z n E N X
  let G:=c30rGSharpFromOriginal D Q p s
  let f:=c30rHeightSlope w
  let L:=c30rSourceL D Q p s z
  let g:=c30rSourceMetric D p
  let a:=Real.sqrt (1-s^2)
  let U:=fun i=>c30rGraphTangentColumn (f z) i
  let Z:=c30rGraphSpatialShift G f z
  let nu:=stationaryGraphNormalCoord G f z
  let B:=c30rNativeLiftCLM g z (c30rSourceLambda s) L (v z)
  let p0:=Real.sqrt (stationaryGraphPressure G f z)
  have lp:0<L:=c30rTrueGlobalLPositive Q s hs _ hf
  have pp:0<p0:=Real.sqrt_pos.mpr hp
  have cl:B (eAxis 0)=L • eAxis 0:=c30rNativeLiftOfKillingClock D Q p s hs v z hz hf norm
  have eB(i:Ix3):B (U i)=E i:=rfl
  have na:n=L^(-(1/3):ℝ) • B nu:=B.map_smul _ _
  have old:eAxis 0=p0⁻¹ • nu+∑i,Z i • U i:=c30rGraphTimeReallySplitsIntoNormalAndShift G f z (c30rPhysicalSharp_symmetric D Q p s z) hp
  have pay:=congrArg (fun x:SpaceTimeModel=>(a/L) • B x) old
  change (a/L) • B (eAxis 0)=(a/L) • B (p0⁻¹ • nu+∑i,Z i • U i) at pay
  rw [cl] at pay;simp only [map_add,map_smul,map_sum,smul_add,Finset.smul_sum,smul_smul,div_mul_cancel₀ _ lp.ne',eB] at pay
  have rpow:L^(1/3:ℝ)*L^(-(1/3):ℝ)=1:=by rw [←Real.rpow_add lp];norm_num
  have mul:N*L^(-(1/3):ℝ)=a/L*p0⁻¹:=by
    change a*L^(1/3:ℝ)/(L*p0)*L^(-(1/3):ℝ)=a/L*p0⁻¹;field_simp [lp.ne',pp.ne'];linear_combination a*rpow
  rw [na,smul_smul,mul];exact pay

#print axioms c30rPhysicalGeneratorDecomposesWithTheOriginalHorizontalShift
end
end EMClassification.Tod4
