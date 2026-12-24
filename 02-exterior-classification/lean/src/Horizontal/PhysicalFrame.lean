import C30RSeatHorizontalGraphNormal
import C30RSeatHorizontalGaugeRealization
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}

def c30rActualHorizontalFrameLaw (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (w:SpaceModel→ℝ) (b:SpaceModel) : Prop :=
  let z:=c30rHeightPoint w b
  let G:=c30rGSharpFromOriginal D Q p s
  let y:=c30rSourceRoom D p z
  let T:=H.T y
  let A:=actualPhysicalD H Q.a Q.b Q.ψ s y
  let L:=c30rGlobalL Q s y
  let a:=Real.sqrt (1-s^2)
  let ν:=mfderiv STModel STModel (c30rSourceRoom D p) z (stationaryGraphNormalCoord G (c30rHeightSlope w) z)
  let tangent:=mfderiv CutModel STModel (c30rLocalGraphInSpacetime D p w) b
  ∃ l:TVec y→L[ℝ]ℝ,C30RNativeRegisteredGauge Q s y l ∧
    let g':=c30rLocalTransformedFiber Q s y l
    let E:=originalHorizontalLift H.g y T l a A (c30rSourceLambda s) (sharpQ (c30rSourceLambda s) (c30rOriginalF H y))
    let n:=E (L^(-(1/3):ℝ) • ν)
    g' n n= -1 ∧ (∀ u:SpaceModel,g' n (E (tangent u))=0) ∧
    (∀ u v:SpaceModel,g' (E (tangent u)) (E (tangent v))=c30rGlobalBaseTensor Q s y (tangent u) (tangent v)) ∧
    (∀ u:SpaceModel,g' (a • T) (E (tangent u))=c30rHorizontalShiftForm H s y (tangent u)) ∧
    -(g' (a • T) n)=c30rScaledPhysicalLapse s L (stationaryGraphPressure G (c30rHeightSlope w) z) ∧ 0< -(g' (a • T) n)

/-- A genuine spacelike stationary graph reads its own actual
horizontal section fields in a true registered local electrovac gauge. -/
theorem c30rTrueGraphRealizesHorizontalFrame
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (hs:s∈Ico (0:ℝ) 1) (w:SpaceModel→ℝ) (b:SpaceModel) (wd:DifferentiableAt ℝ w b)
    (hz:c30rInsideSource H p (c30rHeightPoint w b)) (hf:c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1)
    (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) (c30rHeightPoint w b)) :
    c30rActualHorizontalFrameLaw D Q p s w b := by
  let z:=c30rHeightPoint w b
  let y:=c30rSourceRoom D p z
  let G:=c30rGSharpFromOriginal D Q p s
  let T:=H.T y
  let a:=Real.sqrt (1-s^2)
  let L:=c30rGlobalL Q s y
  let n₀:=stationaryGraphNormalCoord G (c30rHeightSlope w) z
  let J:=mfderiv STModel STModel (c30rSourceRoom D p) z
  let ν:=J n₀
  let S:=mfderiv CutModel STModel (c30rLocalGraphInSpacetime D p w) b
  have inD:y∈H.outside:=by
    letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
    exact (D.product ((actualAxisRepack z).1,(extChartAt CutModel p).symm (actualAxisRepack z).2)).property
  obtain ⟨l,reg,lt⟩:=c30rOriginalEventHasRegisteredFiber Q ⟨y,inD⟩ s ⟨hs.1,hs.2.le⟩
  let A:=actualPhysicalD H Q.a Q.b Q.ψ s y
  let E:=originalHorizontalLift H.g y T l a A (c30rSourceLambda s) (sharpQ (c30rSourceLambda s) (c30rOriginalF H y))
  let n:=E (L^(-(1/3):ℝ) • ν)
  let g':=c30rLocalTransformedFiber Q s y l
  have lp:0<L:=c30rTrueGlobalLPositive Q s ⟨hs.1,hs.2.le⟩ y hf
  have ap:0<a:=Real.sqrt_pos.mpr (by nlinarith only [mul_pos (sub_pos.mpr hs.2) (show 0<1+s by linarith only [hs.1])])
  obtain ⟨un,perp,lapse⟩:=c30rTrueStationaryGraphUnitNormal D Q p s w b wd hz hp
  obtain ⟨unit,orth,price⟩:=c30rTrueTransformedNormalFromSharp Q s hs y hf l lt ν un
  change -(g' (a • T) n)=a*L^(-(2/3):ℝ)*(-c30rGlobalSharpTensor Q s y ν T) at price
  have native: -c30rGlobalSharpTensor Q s y ν T= -chartB G z n₀ (eAxis 0):=by
    have time:J (eAxis 0)=T:=c30rSourceClockIsOriginal D p z hz
    exact congrArg Neg.neg ((congrArg (fun v:TVec y=>c30rGlobalSharpTensor Q s y ν v) time.symm).trans
      (c30rTrueSharpChartAllTangentRead D Q p s z hz n₀ (eAxis 0)).symm)
  have sl:c30rScaledPhysicalLapse s L (stationaryGraphPressure G (c30rHeightSlope w) z)=a*L^(-(2/3):ℝ)*(-chartB G z n₀ (eAxis 0)):=
    c30rScaledPhysicalLapse_is_pairing G _ z (c30rPhysicalSharp_symmetric D Q p s z) (c30rPressure_forces_metric_nonsingular G _ z hp) s L lp
  refine ⟨l,reg,unit,fun u=>orth _ (perp u),fun u v=>(c30rTrueLiftGeometry Q s hs y hf l lt (S u) (S v)).1,
    fun u=>(c30rTrueLiftGeometry Q s hs y hf l lt (S u) ν).2.1,?_,?_⟩
  · rw [price,native,←sl]
  · rw [price]
    exact mul_pos (mul_pos ap (Real.rpow_pos_of_pos lp _)) (lapse.symm ▸ inv_pos.mpr (Real.sqrt_pos.mpr hp))

theorem c30rGenuineHeightReadsOldNorm (D:RestActualOriginalPhysicalEndReceipt H τ) (p:C30RBase H) (w:SpaceModel→ℝ) :
    let b:=c30rModelCenter H p
    c30rInsideSource H p (c30rHeightPoint w b) ∧
    c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)=c30rOldKillingNormAtBase D p := by
  intro b
  let z:=c30rHeightPoint w b
  let z₀:=c30rBaseOrigin H p
  have inside:c30rInsideSource H p z:=by
    letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
    change (actualAxisRepack (c30rHeightPoint w b)).2∈(extChartAt CutModel p).target
    rw [c30rHeightPoint_spatial]
    exact (extChartAt CutModel p).map_source (mem_extChartAt_source p)
  have old:=c30rBaseOrigin_inside H p
  have g:c30rSourceMetric D p z=c30rSourceMetric D p z₀:=by
    rw [show z=z₀+w b • eAxis 0 from c30rHeight_shift_of_zero w b]
    exact c30rSourceMetricFlow D p z₀ old (w b)
  exact ⟨inside,(c30rSourceMetricClock D p z inside).symm.trans
    ((congrArg (fun m=>sharpNorm m stationTime) g).trans (c30rSourceMetricClock D p z₀ old))⟩

#print axioms c30rTrueGraphRealizesHorizontalFrame
#print axioms c30rGenuineHeightReadsOldNorm
end
end EMClassification.Tod4
