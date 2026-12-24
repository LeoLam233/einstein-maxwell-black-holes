import C30RSeatHorizontalMetricJets
import C30RSeatHorizontalMaximalDiv
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}


/-- This is the Levi-Civita divergence (Christoffel trace) of the
physical shift on the original positive graph metric. No auxiliary
Christoffel, coframe, volume derivative, or shift-derivative input. -/
theorem c30rTrueHorizontalDivergenceIsIntrinsic
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H) (p:C30RBase H)
    (s:ℝ) (hs:s∈Ico (0:ℝ) 1) (w:SpaceModel→ℝ) (b:SpaceModel) (wd:ContDiffAt ℝ 2 w b)
    (hz:c30rInsideSource H p (c30rHeightPoint w b)) (hf:c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1)
    (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) (c30rHeightPoint w b)) :
    let h:=c30rTrueInducedHorizontalGram D Q p s w
    let X:=c30rGenuineHorizontalShift D Q p s w
    c30rOriginalHorizontalDivergence D Q p s w b=actualHorizontalIntrinsicDivergence h X b := by
  intro h X
  let G:=c30rGSharpFromOriginal D Q p s
  let B:=c30rPulledSpatialFlux G w
  let a:=Real.sqrt (1-s^2)
  let ρ:=actualHorizontalChartDensity h
  have zone:s∈Icc (0:ℝ) 1:=⟨hs.1,hs.2.le⟩
  have d:=wd.differentiableAt (by norm_num)
  have dd:=(wd.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  obtain ⟨fd,_⟩:=c30rTrueFourDivergenceIsOwnGraphFlux D Q p s zone w b d dd hz hf hp
  have chamber:=c30rTrueHorizontalGraphChamberAt D Q p s zone w b wd hz hf hp
  have det:0<(h b).det:=(c30rTruePhysicalHorizontalVolumeOnActualGraph D Q p s zone w b d hz hf hp).1
  have hD:=c30rTrueHorizontalGramDifferentiable D Q p s zone w b wd hz hf hp
  have ρp:0<ρ b:=Real.sqrt_pos.mpr det
  have ρd:=(actualHorizontal_density_chart_partial h b 0 det hD).1
  have xd (i:Ix3):DifferentiableAt ℝ (fun x=>X x i) b:=by
    have eq:(fun x=>X x i)=ᶠ[𝓝 b](fun x=> -a*B i x/ρ x):=by
      filter_upwards [chamber] with x k
      have pos:0<ρ x:=Real.sqrt_pos.mpr (c30rTruePhysicalHorizontalVolumeOnActualGraph D Q p s zone w x k.1 k.2.1 k.2.2.1 k.2.2.2).1
      apply (eq_div_iff pos.ne').mpr
      rw [mul_comm]
      exact c30rPhysicalHorizontalCurrentEqualsSharpFlux D Q p s hs w x k.1 k.2.1 k.2.2.1 k.2.2.2 i
    exact (c30rScalarQuotientJet ((fd i).const_mul (-a)) ρd ρp.ne').congr_of_eventuallyEq eq
  have sy:∀ᶠ x in 𝓝 b,(h x).transpose=h x:=Eventually.of_forall (c30rTrueHorizontalGramSymmetric D Q p s w)
  have paid:=actualHorizontal_density_divergence_true h X b det hD sy xd
  change (∑ i,fderiv ℝ (fun x=>ρ x*X x i) b (horizontalSpatialAxis i))/ρ b=_
  rw [paid];field_simp [show ρ b≠0 from ρp.ne'];ring

theorem c30rTrueSharpEquationIffIntrinsicGeometry
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H) (p:C30RBase H)
    (s:ℝ) (hs:s∈Ico (0:ℝ) 1) (w:SpaceModel→ℝ) (b:SpaceModel) (wd:ContDiffAt ℝ 2 w b)
    (hz:c30rInsideSource H p (c30rHeightPoint w b)) (hf:c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1)
    (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) (c30rHeightPoint w b)) :
    c30rTrueSharpGraphEquation (c30rGSharpFromOriginal D Q p s) w b ↔
      actualHorizontalIntrinsicDivergence (c30rTrueInducedHorizontalGram D Q p s w) (c30rGenuineHorizontalShift D Q p s w) b=0 := by
  rw [←c30rTrueHorizontalDivergenceIsIntrinsic D Q p s hs w b wd hz hf hp]
  exact c30rTrueSharpEquationIffHorizontalDivergence D Q p s hs w b wd hz hf hp

#print axioms c30rTrueSharpEquationIffIntrinsicGeometry
end
end EMClassification.Tod4
