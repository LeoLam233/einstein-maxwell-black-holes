import TOD6_HORIZON_ACTUAL_GRAPH_DEFINING_TEST_FLUX_R2
import TOD6_ACTUAL_AFFINE_GRADIENT_SMOOTH

open Set Filter Function
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]

theorem horizon_actual_affine_conormal_density_continuousOn
    (g : MetricField M) (hg : SmoothTwoTensor g) (hLor : LorentzSignature g)
    (p : M) (z₀ : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (b : SpaceModel → ℝ) (hb : ContDiff ℝ ∞ b) {O : Set SpaceModel}
    (hO : ∀ x ∈ O, z₀+L (fluxBoxFrame 1 (by norm_num) (b x,x)) ∈ (extChartAt STModel p).target) :
    let G := nullFluxBoxMetric (coordTensor g p) z₀ L
    let X := fun x : SpaceModel => fluxBoxFrame 1 (by norm_num) (b x,x)
    let r := horizonActualGraphDefining b
    ContinuousOn (fun x => chartVolumeDensity G (X x) *
      chartB G (X x) (chartGradient G r (X x)) (chartGradient G r (X x))) O := by
  dsimp only
  let G := nullFluxBoxMetric (coordTensor g p) z₀ L
  let X := fun x : SpaceModel => fluxBoxFrame 1 (by norm_num) (b x,x)
  let r := horizonActualGraphDefining b
  have hCr : ContDiff ℝ ∞ r :=
    (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0).contDiff.sub (hb.comp nullAreaGraphProjection.contDiff)
  have hX : Continuous X :=
    (fluxBoxFrame 1 (by norm_num)).continuous.comp (hb.continuous.prodMk continuous_id)
  intro x hx
  let y := X x
  have hZ := hO x hx
  have hD : (G y).det < 0 := nullArea_affineMetric_det_negative _ _ _ _
    (actualWritten_lorentz_det_negative g hLor p hZ)
  have hG := nullArea_actual_affineMetric_contDiffAt g hg p z₀ y L hZ
  have hV := nullArea_chartGradient_contDiffAt G hG hD.ne (hCr.contDiffAt.of_le (by norm_num))
  have hρ := nullArea_volumeFactor_contDiffAt G hD hG
  have hR := ((hCr.contDiffAt : ContDiffAt ℝ ∞ r y).of_le
    (by norm_num : (0+1:WithTop ENat) ≤ ∞)).fderiv_right_succ
  have hP : ContinuousAt (fun q => (fderiv ℝ r q) (chartGradient G r q)) y :=
    hR.continuousAt.clm_apply hV.continuousAt
  have hF : ContinuousAt ((fun y : SpaceTimeModel => chartVolumeDensity G y *
      fderiv ℝ r y (chartGradient G r y)) ∘ X) x :=
    (show ContinuousAt (fun y : SpaceTimeModel => chartVolumeDensity G y *
      fderiv ℝ r y (chartGradient G r y)) (X x) from hρ.continuousAt.mul hP).comp
        (hX.continuousAt (x:=x))
  have hRead (a : SpaceModel) (ha : a ∈ O) :
      chartVolumeDensity G (X a) *
        chartB G (X a) (chartGradient G r (X a)) (chartGradient G r (X a)) =
      chartVolumeDensity G (X a)*fderiv ℝ r (X a) (chartGradient G r (X a)) := by
    have hZa := hO a ha
    have hDa : (G (X a)).det < 0 := nullArea_affineMetric_det_negative _ _ _ _
      (actualWritten_lorentz_det_negative g hLor p hZa)
    exact congrArg (fun z : ℝ => chartVolumeDensity G (X a)*z)
      (chartGradient_pair G r (X a) (chartGradient G r (X a)) (isUnit_iff_ne_zero.mpr hDa.ne))
  change ContinuousWithinAt (fun a => chartVolumeDensity G (X a) *
    chartB G (X a) (chartGradient G r (X a)) (chartGradient G r (X a))) O x
  exact hF.continuousWithinAt.congr (fun a ha => hRead a ha) (hRead x hx)

end
end EMClassification
#print axioms EMClassification.horizon_actual_affine_conormal_density_continuousOn
