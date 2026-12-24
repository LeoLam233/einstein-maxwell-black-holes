import C30RSeatHorizontalIntrinsicEquation
import C30RSeatHorizontalShapeTraceAlgebra
import C30RSeatHorizontalPhysicalCurvature
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}


def c30rOriginalMeasuredGraphLapse (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (w:SpaceModel→ℝ) (b:SpaceModel):ℝ:=
  c30rScaledPhysicalLapse s (c30rGlobalL Q s (c30rLocalGraphInSpacetime D p w b))
    (stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) (c30rHeightPoint w b))

/-- The stationary-coordinate formula for K including its actual
vertical-curvature correction, not the ordinary slice shape after
setting curvature to zero. -/
def c30rOriginalStationaryShape (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (w:SpaceModel→ℝ) (b:SpaceModel):Matrix Ix3 Ix3 ℝ:=
  c30rSymmetricKillingShape (c30rTrueInducedHorizontalGram D Q p s w) (c30rGenuineHorizontalShift D Q p s w)
    (c30rTrueHorizontalCurvature D Q p s w b) (c30rOriginalMeasuredGraphLapse D Q p s w b) b

theorem c30rTrueSharpEquationIffKillingShapeTrace
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H) (p:C30RBase H)
    (s:ℝ) (hs:s∈Ico (0:ℝ) 1) (w:SpaceModel→ℝ) (b:SpaceModel) (wd:ContDiffAt ℝ 2 w b)
    (hz:c30rInsideSource H p (c30rHeightPoint w b)) (hf:c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1)
    (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) (c30rHeightPoint w b)) :
    let h:=c30rTrueInducedHorizontalGram D Q p s w
    let X:=c30rGenuineHorizontalShift D Q p s w
    let N:=c30rOriginalMeasuredGraphLapse D Q p s w b
    let K:=c30rOriginalStationaryShape D Q p s w b
    N*Matrix.trace ((h b)⁻¹*K)= -actualHorizontalIntrinsicDivergence h X b ∧
      (c30rTrueSharpGraphEquation (c30rGSharpFromOriginal D Q p s) w b ↔ Matrix.trace ((h b)⁻¹*K)=0) := by
  intro h X N K
  have zone:s∈Icc (0:ℝ) 1:=⟨hs.1,hs.2.le⟩
  have det:0<(h b).det:=(c30rTruePhysicalHorizontalVolumeOnActualGraph D Q p s zone w b (wd.differentiableAt (by norm_num)) hz hf hp).1
  have a:0<Real.sqrt (1-s^2):=Real.sqrt_pos.mpr (by nlinarith only [mul_pos (sub_pos.mpr hs.2) (show 0<1+s by linarith only [hs.1])])
  have lp:=c30rTrueGlobalLPositive Q s zone _ hf
  have np:0<N:=div_pos (mul_pos a (Real.rpow_pos_of_pos lp _)) (mul_pos lp (Real.sqrt_pos.mpr hp))
  have e:N*Matrix.trace ((h b)⁻¹*K)= -actualHorizontalIntrinsicDivergence h X b:=
    c30rOriginalKillingShapeTrace h X b (c30rTrueHorizontalGramSymmetric D Q p s w b) (isUnit_iff_ne_zero.mpr det.ne')
      (c30rTrueHorizontalCurvature D Q p s w b) (c30rTrueHorizontalCurvatureSkew D Q p s w b) N np
  refine ⟨e,?_⟩
  rw [c30rTrueSharpEquationIffIntrinsicGeometry D Q p s hs w b wd hz hf hp]
  change actualHorizontalIntrinsicDivergence h X b=0 ↔ Matrix.trace ((h b)⁻¹*K)=0
  constructor
  · intro hd;rw [hd,neg_zero] at e;exact (mul_eq_zero.mp e).resolve_left np.ne'
  · intro kt;rw [kt,mul_zero] at e;exact neg_eq_zero.mp e.symm

#print axioms c30rTrueSharpEquationIffKillingShapeTrace
end
end EMClassification.Tod4
