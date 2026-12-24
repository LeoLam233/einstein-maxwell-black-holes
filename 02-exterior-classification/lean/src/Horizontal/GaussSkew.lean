import C30RSeatHorizontalRankDivergence
import C30RSeatHorizontalElectrovacBracket
import C30RSeatHorizontalRegisteredLapse
import C30RSeatHorizontalFirstJetSkew
import C30RSeatHorizontalMeasuredCurvature
import C30RSeatHorizontalPhysicalShapeTrace
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



/-- Unsplit horizontal second fundamental tensor in the actual affine
electrovac gauge: the antisymmetric cost of the very same true ambient
normal derivative is N times the ORIGINAL gauge-free theta curvature.
This is the missing bracket slot consumed by the Raychaudhuri square. -/
theorem c30rMeasuredNormalDerivativePaysItsActualThetaBracket
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H) (p:C30RBase H)
    (s:ℝ) (hs:s∈Ico (0:ℝ) 1) (w:SpaceModel→ℝ) (b:SpaceModel) (wd:ContDiffAt ℝ 2 w b)
    (hz:c30rInsideSource H p (c30rHeightPoint w b)) (hf:c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1)
    (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) (c30rHeightPoint w b))
    {q:H.outside} (W:ActualAffinePhysicalBox H q) (l:SpaceTimeModel→V4) (F:SpaceTimeModel→SpaceTimeModel)
    (orient:W.c30rPositive Q) (good:W.c30rPrimitive Q s l) (st:∀i,translationInvariantOn (eAxis 0) (fun x=>l x i) W.dom)
    (fs:ContDiffAt ℝ ∞ F (c30rHeightPoint w b)) (time:∀(x:SpaceTimeModel)(t:ℝ),F (x+t • eAxis 0)=F x+t • eAxis 0)
    (phys:∀ᶠ x in 𝓝 (c30rHeightPoint w b),F x∈W.dom ∧ c30rOriginalBoxRead W (F x)=c30rSourceRoom D p x) (i j:Ix3):
    let z:=c30rHeightPoint w b
    let v:=c30rReadOne F l
    let A:=c30rSourceRankField D Q p s v
    let n:=c30rTrueRankedNormal D Q p s v (c30rHeightSlope w)
    let e:=fun i x=>c30rNativeHorizontalGraphColumn D Q p s v w x i
    let K:=c30rLeviCivitaShape A n z (fun i=>e i z)
    let Ω:=c30rTrueHorizontalCurvature D Q p s w b
    let N:=c30rOriginalMeasuredGraphLapse D Q p s w b
    chartB A z (chartCovariantVectorSlot A n z (e i z)) (e j z)=K i j+N*Ω i j/2 := by
  intro z v A n e K Ω N
  let G:=c30rGSharpFromOriginal D Q p s
  let f:=c30rHeightSlope w
  let Y:=Real.sqrt (1-s^2) • eAxis 0
  have sC:s∈Icc (0:ℝ) 1:=⟨hs.1,hs.2.le⟩
  have spa:c30rSpatialProjection z=b:=c30rHeightPoint_spatial w b
  have dd:DifferentiableAt ℝ (fderiv ℝ w) (c30rSpatialProjection z):=spa.symm ▸ (wd.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  obtain ⟨norm,vd,vt⟩:=c30rPhysicalSourceGaugeSuppliesItsOwnJets D Q p s z W l good st F fs time phys
  have dG:DifferentiableAt ℝ G z:=(c30rRealParameterFderivFormula D Q p z hz hf s sC).1
  have Gj:MetricJetAt G z:=fun i j=>differentiableAt_pi.mp (differentiableAt_pi.mp dG i) j
  have ff:DifferentiableAt ℝ f z:=(c30rPhysicalHeightHessianJet w z dd).1
  have pos:∀ᶠ x in 𝓝 z,0<stationaryGraphPressure G f x:=(c30rTrueSharpGraphPressureContinuousAt G f z Gj ff hp).eventually (Ioi_mem_nhds hp)
  have chamber:=c30rWholeOriginalChamberNear D Q p z hz hf
  obtain ⟨jet,neg,sy,nd,_⟩:=c30rActualRankFieldAndNormalJets D Q p s sC w z hz hf dd hp v norm vd
  have ed(k:Ix3):DifferentiableAt ℝ (e k) z:=by
    let C:=c30rTrueLiftVerticalCoefficient D Q p s v w k
    have d:DifferentiableAt ℝ C z:=(c30rTrueVerticalCoefficientJets D Q p s sC w z hz hf dd v vd vt k).1
    have eq:e k=(fun y=>eAxis k.succ+C y • eAxis 0):=funext (fun x=>c30rHorizontalBasisHasTheTrueVerticalCoefficient D Q p s v w x k)
    rw [eq];exact (differentiableAt_const _).add (d.smul (differentiableAt_const _))
  have perp(k:Ix3):∀ᶠ x in 𝓝 z,chartB A x (n x) (e k x)=0:=by
    filter_upwards [pos,chamber,norm] with x px h wv
    exact c30rActualRankNormalPerpendicularAtEveryHeight D Q p s sC v w x h.1 h.2 wv px k
  have br:=c30rActualElectrovacBracketIsOriginalThetaCurvature D Q p s hs w b wd hz hf W l F orient good st fs time phys i j
  have skew:=c30rFirstJetHorizontalSkew A n (e i) (e j) z Y jet neg.ne sy nd (ed i) (ed j) (perp i) (perp j) (Ω i j) br
  have nr: -chartB A z (n z) Y=N:=c30rMeasuredNativeRankLapse D Q p s sC v f z hz hf norm.self_of_nhds hp
  rw [nr] at skew
  have S:=c30rJetMetricPairSym A z (sy z)
  change _=(2:ℝ)⁻¹*(chartB A z (e i z) (chartCovariantVectorSlot A n z (e j z))+
    chartB A z (e j z) (chartCovariantVectorSlot A n z (e i z)))+N*Ω i j/2
  rw [S (e i z) _,S (e j z) _]
  linarith only [skew]

#print axioms c30rMeasuredNormalDerivativePaysItsActualThetaBracket
end
end EMClassification.Tod4
