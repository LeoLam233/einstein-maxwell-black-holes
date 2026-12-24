import DOC_ACTUAL_FLOWBOX_FIXED_SLICE_CHART
import DOC_ACTUAL_FLOWBOX_SAME_SLICE_SMOOTH_OVERLAP_R2

open Set
open scoped Manifold ContDiff Topology
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ActualOrbitChartData.transition_smooth
    {H : ClassificationInput (M:=M) (S:=S)} {x y : H.outside} {i j : Fin 4}
    {hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0}
    {hj : actualFlowboxCoordinate j (H.actualFlowboxChartVelocity y) ≠ 0}
    {D₁ : ActualOrbitSliceData H x i hi} {D₂ : ActualOrbitSliceData H y j hj}
    (C₁ : ActualOrbitChartData D₁) (C₂ : ActualOrbitChartData D₂) :
    ContDiffOn ℝ ∞ (C₁.chart.symm.trans C₂.chart) (C₁.chart.symm.trans C₂.chart).source := by
  intro z hz
  rw [OpenPartialHomeomorph.trans_source] at hz
  have hq₁ := C₁.chart.map_target hz.1
  have hq₂ := hz.2
  rw [C₁.source_exact] at hq₁
  rw [C₂.source_exact] at hq₂
  obtain ⟨v₀,hv⟩ := hq₁
  obtain ⟨w₀,hw⟩ := hq₂
  obtain ⟨O,hOV,hO,hvO,ψ,hψmap,hψ,_,hquot⟩ :=
    D₁.smooth_overlap D₂ v₀.property w₀.property (hv.trans hw.symm)
  let E₁ := H.actualFlowboxTransverseEquiv x i hi
  let E₂ := H.actualFlowboxTransverseEquiv y j hj
  let U : Set SpaceModel := E₁ '' O
  have hU : IsOpen U := E₁.toHomeomorph.isOpenMap _ hO
  have hz0 : E₁ v₀.val = z := (C₁.coord_exact v₀).symm.trans
    ((congrArg (fun q => C₁.chart q) hv).trans (C₁.chart.right_inv hz.1))
  have hzU : z ∈ U := ⟨v₀.val,hvO,hz0⟩
  have hmap : MapsTo (fun t : SpaceModel => E₁.symm t) U O := by
    rintro _ ⟨v,hv,rfl⟩
    simpa only [E₁.symm_apply_apply] using hv
  have hE₁ : ContDiff ℝ ∞ (fun t : SpaceModel => E₁.symm t) :=
    E₁.symm.toContinuousLinearMap.contDiff
  have hE₂ : ContDiffOn ℝ ∞ (fun t : (actualFlowboxCoordinate j).ker => E₂ t) univ :=
    E₂.toContinuousLinearMap.contDiff.contDiffOn
  have hs : ContDiffOn ℝ ∞ (fun t => E₂ (ψ (E₁.symm t))) U :=
    hE₂.comp (hψ.comp hE₁.contDiffOn hmap) (fun _ _ => mem_univ _)
  have hEq : (C₁.chart.symm.trans C₂.chart : SpaceModel → SpaceModel) =ᶠ[𝓝 z]
      (fun t => E₂ (ψ (E₁.symm t))) := by
    filter_upwards [hU.mem_nhds hzU] with t ht
    obtain ⟨v,hvO,rfl⟩ := ht
    change C₂.chart (C₁.chart.symm (E₁ v)) = E₂ (ψ (E₁.symm (E₁ v)))
    rw [E₁.symm_apply_apply, C₁.inverse_read ⟨v,hOV hvO⟩, hquot v hvO]
    exact C₂.coord_exact ⟨ψ v,hψmap hvO⟩
  exact ((hs.contDiffAt (hU.mem_nhds hzU)).congr_of_eventuallyEq hEq).contDiffWithinAt

end EMClassification

#print axioms EMClassification.ActualOrbitChartData.transition_smooth
