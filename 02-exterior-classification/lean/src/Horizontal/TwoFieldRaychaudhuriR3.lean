import C30RSeatHorizontalMeasuredSquare
import C30RSeatHorizontalMeasuredRicci
import C30RSeatHorizontalConnectionJet
import C30RSeatHorizontalNativeSmoothRank
import C30RSeatHorizontalMaximalRoom
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



-- The same geometric functions recur on both sides of the imported
-- physical equations. Their typed jet and matrix readings suffice.
attribute [local irreducible] c30rSourceRankField c30rTrueRankedNormal
  c30rNativeHorizontalGraphColumn c30rLeviCivitaShape c30rTrueHorizontalCurvature
  chartVectorDivergence chartCovariantVectorSlot

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Actual Raychaudhuri price in the regular electrovac register, without
an independent congruence, connection, lapse, curvature vector, Jacobi
tensor, Maxwell stress, or ambient maximality premise. -/
theorem c30rSameTrueHorizontalHeightPaysItsFullTwoFieldRaychaudhuri
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H) (p:C30RBase H)
    (s:ℝ) (hs:s∈Ico (0:ℝ) 1) (w:SpaceModel→ℝ) (b:SpaceModel) (wd:ContDiffAt ℝ ∞ w b)
    (hz:c30rInsideSource H p (c30rHeightPoint w b)) (hf:c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1)
    (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) (c30rHeightPoint w b))
    (max:∀ᶠ a in 𝓝 b,c30rTrueSharpGraphEquation (c30rGSharpFromOriginal D Q p s) w a)
    {q:H.outside} (W:ActualAffinePhysicalBox H q) (l:SpaceTimeModel→V4) (F:SpaceTimeModel→SpaceTimeModel)
    (orient:W.c30rPositive Q) (good:W.c30rPrimitive Q s l) (st:∀i,translationInvariantOn (eAxis 0) (fun x=>l x i) W.dom)
    (fs:ContDiffAt ℝ ∞ F (c30rHeightPoint w b)) (time:∀(x:SpaceTimeModel)(t:ℝ),F (x+t • eAxis 0)=F x+t • eAxis 0)
    (phys:∀ᶠ x in 𝓝 (c30rHeightPoint w b),F x∈W.dom ∧ c30rOriginalBoxRead W (F x)=c30rSourceRoom D p x) (jac:IsUnit (actualChartJacobian F (c30rHeightPoint w b)).det):
    let z:=c30rHeightPoint w b
    let v:=c30rReadOne F l
    let A:=c30rSourceRankField D Q p s v
    let n:=c30rTrueRankedNormal D Q p s v (c30rHeightSlope w)
    let e:=c30rNativeHorizontalGraphColumn D Q p s v w z
    let h:=c30rTrueInducedHorizontalGram D Q p s w b
    let K:=c30rLeviCivitaShape A n z e
    let Ω:=c30rTrueHorizontalCurvature D Q p s w b
    let N:=c30rOriginalMeasuredGraphLapse D Q p s w b
    let J:=actualChartJacobian F z
    let t:=Real.arccos s
    let P:=W.c30rMetric Q l t
    let U:=W.c30rFirst Q l t
    let V:=W.c30rSecond Q l t
    let stress:=J.transpose*((2:ℝ) • (Matrix.of (emStress P (readRealTwo U) (F z))+Matrix.of (emStress P (readRealTwo V) (F z))))*J
    chartVectorDivergence A (fun y=>chartCovariantVectorSlot A n y (n y)) z=
      ((h⁻¹*K)*(h⁻¹*K)).trace+(N/2)^2*((h⁻¹*Ω)*(h⁻¹*Ω)).trace+∑i:Ix4,∑j:Ix4,stress i j*n z i*n z j := by
  intro z v A n e h K Ω N J t P U V stress
  have sc:s∈Icc (0:ℝ) 1:=⟨hs.1,hs.2.le⟩
  have wd2:ContDiffAt ℝ 2 w b:=wd.of_le (by norm_num)
  have wz:ContDiffAt ℝ ∞ w (c30rSpatialProjection z):=(show c30rSpatialProjection z=b from c30rHeightPoint_spatial w b).symm ▸ wd
  have vs(i:Ix4):ContDiffAt ℝ ∞ (fun x=>v x i) z:=c30rGraphGaugeIsSmoothInTheSameRegister W Q s l good F z fs phys.self_of_nhds.1 i
  obtain ⟨As,Ns⟩:=c30rTrueSmoothRankAndNormal D Q p s sc w z wz hz hf hp v vs
  obtain ⟨norm,vd,_⟩:=c30rPhysicalSourceGaugeSuppliesItsOwnJets D Q p s z W l good st F fs time phys
  have dd:DifferentiableAt ℝ (fderiv ℝ w) (c30rSpatialProjection z):=(wz.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have an:(A z).det≠0:=(c30rActualRankFieldAndNormalJets D Q p s sc w z hz hf dd hp v norm vd).2.1.ne
  have sy (y : SpaceTimeModel) : (A y).transpose=A y := by
    unfold A c30rSourceRankField
    exact c30rGaugeRankSym (c30rSourceMetric D p y) (v y)
      (c30rOriginalActiveD D Q p s y) (c30rSourceMetricSym D p y)
  have A3 : ContDiffAt ℝ 3 A z := As.of_le (by norm_num)
  have n2 : ContDiffAt ℝ 2 n z := Ns.of_le (by norm_num)
  have con : ∀ᶠ y in 𝓝 z,MetricConnectionAt A y :=
    c30rC3MetricGivesWholeConnectionGerm A z A3 an sy
  have dn : ∀ᶠ y in 𝓝 z,DifferentiableAt ℝ n y :=
    ((n2.of_le (m:=1) (by norm_num)).eventually (by norm_num)).mono (fun _ a=>a.differentiableAt (by norm_num))
  have zero : chartVectorDivergence A n=ᶠ[𝓝 z]fun _=>(0:ℝ) :=
    c30rRealMaximalSectionPaysAnAmbientDivergenceGerm D Q p s sc w b (wd.of_le (by norm_num))
      hz hf hp max W l F good st fs time phys
  let B := chartCovariantVectorSlot A n z
  have sq : chartCLMTrace (B.comp B)=
      ((h⁻¹*K)*(h⁻¹*K)).trace+(N/2)^2*((h⁻¹*Ω)*(h⁻¹*Ω)).trace :=
    c30rActualRegisteredNormalSquareIsTheHorizontalRaychaudhuriPrice D Q p s hs w b wd2 hz hf hp
      W l F orient good st fs time phys
  have ric : Matrix.of (ricci A z)=stress :=
    c30rActualRankRicciIsItsRegisteredTwoMaxwellStress D Q p s sc z hz hf W l F orient good fs jac time phys
  have st' (i j:Ix4) : ricci A z i j=stress i j := congrArg (fun m:R4=>m i j) ric
  have rr := actualRaychaudhuri_same_connection A n z con.self_of_nhds con n2 dn
  dsimp only at rr
  have d0:fderiv ℝ (fun _:SpaceTimeModel=>(0:ℝ)) z=0:=(hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) z).fderiv
  rw [zero.fderiv_eq,d0,ContinuousLinearMap.zero_apply,zero_add,sq] at rr
  simpa only [st'] using rr

#print axioms c30rSameTrueHorizontalHeightPaysItsFullTwoFieldRaychaudhuri
end
end EMClassification.Tod4
