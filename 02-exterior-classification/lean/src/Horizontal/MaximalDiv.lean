import C30RSeatHorizontalShiftCurrent
import C30RSeatHorizontalRegularRoom
import TOD4_HORIZONTAL_ACTUAL_INTRINSIC_DENSITY_DIVERGENCE_R4
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}

/-- The horizontal divergence uses the induced h on the physical graph
and the actual contravariant shift dual to g'(Y,E·). -/
def c30rOriginalHorizontalDivergence
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (w:SpaceModel→ℝ) (b:SpaceModel):ℝ:=
  horizontalDensitizedDivergence (actualHorizontalChartDensity (c30rTrueInducedHorizontalGram D Q p s w))
    (c30rGenuineHorizontalShift D Q p s w) b

/-- In every genuine original graph room, the zero four-dimensional
sharp mean curvature is equivalent to zero horizontal divergence of
the actual physical shift. The factor relating the two equations is
the physical volume price, proved nonzero on the spacelike chamber. -/
theorem c30rTrueSharpEquationIffHorizontalDivergence
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H) (p:C30RBase H)
    (s:ℝ) (hs:s∈Ico (0:ℝ) 1) (w:SpaceModel→ℝ) (b:SpaceModel) (wd:ContDiffAt ℝ 2 w b)
    (hz:c30rInsideSource H p (c30rHeightPoint w b)) (hf:c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1)
    (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) (c30rHeightPoint w b)) :
    c30rTrueSharpGraphEquation (c30rGSharpFromOriginal D Q p s) w b ↔ c30rOriginalHorizontalDivergence D Q p s w b=0 := by
  let h:=c30rTrueInducedHorizontalGram D Q p s w
  let X:=c30rGenuineHorizontalShift D Q p s w
  let G:=c30rGSharpFromOriginal D Q p s
  let z:=c30rHeightPoint w b
  let B:=c30rPulledSpatialFlux G w
  let a:=Real.sqrt (1-s^2)
  let ρ:=actualHorizontalChartDensity h
  have zone:s∈Icc (0:ℝ) 1:=⟨hs.1,hs.2.le⟩
  have d:=wd.differentiableAt (by norm_num)
  have dd:=(wd.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  obtain ⟨fd,div⟩:=c30rTrueFourDivergenceIsOwnGraphFlux D Q p s zone w b d dd hz hf hp
  have chamber:=c30rTrueHorizontalGraphChamberAt D Q p s zone w b wd hz hf hp
  have eq (i:Ix3):(fun x=>ρ x*X x i)=ᶠ[𝓝 b](fun x=> -a*B i x):=by
    filter_upwards [chamber] with x k
    exact c30rPhysicalHorizontalCurrentEqualsSharpFlux D Q p s hs w x k.1 k.2.1 k.2.2.1 k.2.2.2 i
  have obs(i:Ix3):fderiv ℝ (fun x=>ρ x*X x i) b (horizontalSpatialAxis i)= -a*fderiv ℝ (B i) b (endUnitAxis i):=by
    rw [actualHorizontal_axes_same_as_intrinsic,(eq i).fderiv_eq]
    have der:=((fd i).hasFDerivAt.const_mul (-a)).fderiv
    exact DFunLike.congr_fun der (endUnitAxis i)
  have ap:0<a:=Real.sqrt_pos.mpr (by nlinarith only [mul_pos (sub_pos.mpr hs.2) (show 0<1+s by linarith only [hs.1])])
  have pv:0<chartVolumeDensity G z:=Real.sqrt_pos.mpr (abs_pos.mpr (c30rTrueSharpChartNegativeDet D Q p s zone _ z hz hf hp).ne)
  have hpos:0<ρ b:=Real.sqrt_pos.mpr (c30rTruePhysicalHorizontalVolumeOnActualGraph D Q p s zone w b d hz hf hp).1
  change chartVectorDivergence G (stationaryGraphNormalCoord G (c30rHeightSlope w)) z=0 ↔
    (∑ i,fderiv ℝ (fun x=>ρ x*X x i) b (horizontalSpatialAxis i))/ρ b=0
  change chartVectorDivergence G (stationaryGraphNormalCoord G (c30rHeightSlope w)) z=(∑ i,fderiv ℝ (B i) b (endUnitAxis i))/chartVolumeDensity G z at div
  rw [div]
  simp only [obs,←Finset.mul_sum,div_eq_zero_iff,pv.ne',hpos.ne',or_false,mul_eq_zero,neg_eq_zero,ap.ne',false_or]

#print axioms c30rTrueSharpEquationIffHorizontalDivergence
end
end EMClassification.Tod4
