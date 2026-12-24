import C30RSeatHorizontalPhysicalKillingSplit
import C30RSeatHorizontalGenuineGram
import C30RSeatHorizontalIntrinsicEquation
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



/-- Actual spatial volume form multiplied by the measured lapse equals
the rescaled true four-volume on THIS graph, even with nonzero shift.
This identity is used on a neighbourhood before differentiating. -/
theorem c30rMeasuredHorizontalLapseVolumeIsTheNativeStationaryDensity
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H) (p:C30RBase H)
    (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (v:SpaceTimeModel→V4) (w:SpaceModel→ℝ) (b:SpaceModel) (wd:DifferentiableAt ℝ w b)
    (hz:c30rInsideSource H p (c30rHeightPoint w b)) (hf:c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1)
    (norm:v (c30rHeightPoint w b) 0=1-c30rOriginalActiveD D Q p s (c30rHeightPoint w b))
    (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) (c30rHeightPoint w b)):
    let z:=c30rHeightPoint w b
    let h:=c30rTrueInducedHorizontalGram D Q p s w
    let A:=c30rSourceRankField D Q p s v
    let N:=c30rOriginalMeasuredGraphLapse D Q p s w b
    0<actualHorizontalChartDensity h b ∧
      actualHorizontalChartDensity h b*N=Real.sqrt (1-s^2)*chartVolumeDensity A z := by
  intro z h A N
  let G:=c30rGSharpFromOriginal D Q p s
  let V:=chartVolumeDensity G z
  let L:=c30rSourceL D Q p s z
  let a:=Real.sqrt (1-s^2)
  let P:=Real.sqrt (stationaryGraphPressure G (c30rHeightSlope w) z)
  have lp:0<L:=c30rTrueGlobalLPositive Q s hs _ hf
  have pp:0<P:=Real.sqrt_pos.mpr hp
  obtain ⟨den,rho⟩:=c30rTruePhysicalHorizontalVolumeOnActualGraph D Q p s hs w b wd hz hf hp
  change L⁻¹*Real.sqrt (h b).det=P*V at rho
  have four:chartVolumeDensity A z=L^(1/3:ℝ)*V:=(c30rTrueSourceFourVolumeAfterRank D Q p s hs v z hz hf norm).2
  refine ⟨Real.sqrt_pos.mpr den,?_⟩
  change Real.sqrt (h b).det*(a*L^(1/3:ℝ)/(L*P))=a*chartVolumeDensity A z
  rw [four];field_simp [lp.ne',pp.ne'] at rho ⊢;rw [rho]

#print axioms c30rMeasuredHorizontalLapseVolumeIsTheNativeStationaryDensity
end
end EMClassification.Tod4


