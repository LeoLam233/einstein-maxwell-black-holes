import NULL_AREA_ACTUAL_WAVE_GLOBAL
import TOD6_WAVE_CHART_CONTINUOUS
import NULL_AREA_ACTUAL_VOLUME_GLOBAL
import NULL_AREA_ACTUAL_VOLUME_NEGATIVE_R3
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Genuine original wave of a smooth test is continuous, independent
of the choice of a centered chart at each spacetime point. -/
theorem actualNullAreaWave_continuous {φ : M → ℝ} (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ) :
    Continuous (H.actualNullAreaWave φ) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let e := extChartAt STModel p
  let G := coordTensor H.g p
  let f := φ ∘ e.symm
  have hz : e p ∈ e.target := mem_extChartAt_target p
  have hG (x : SpaceTimeModel) (hx : x ∈ e.target) (i j : Ix4) :
      ContDiffAt ℝ 1 (fun y => G y i j) x := by
    have hB : ContDiffAt ℝ 1 (chartB G) x :=
      ((actualChartB_smooth H.g H.g_smooth p).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds hx)).of_le (by simp)
    have he : (fun y => G y i j) = (fun y => chartB G y (eAxis i) (eAxis j)) :=
      funext fun y => (chartB_axes G y i j).symm
    rw [he]
    exact (hB.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hd (x : SpaceTimeModel) (hx : x ∈ e.target) : (G x).det < 0 :=
    actualWritten_lorentz_det_negative H.g H.lorentz p hx
  have hs (x : SpaceTimeModel) (_hx : x ∈ e.target) : (G x).transpose = G x := by
    ext i j
    rw [Matrix.transpose_apply,← chartB_axes G x j i,← chartB_axes G x i j]
    exact chartB_symm H.g H.lorentz p x _ _
  have hw := nullArea_chartWave_continuousAt G f (isOpen_extChartAt_target p) hz hG
    (fun _ hx => nullArea_actualTestWrite_smooth hφ p hx) hd hs
  have hC : ContinuousAt e p := (continuousOn_extChartAt p).continuousAt
    ((isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source p))
  apply (hw.comp hC).congr_of_eventuallyEq
  have hSrc : IsOpen e.source := isOpen_extChartAt_source p
  have hpt : p ∈ e.source := mem_extChartAt_source p
  filter_upwards [hSrc.eventually_mem hpt] with x hx
  exact H.actualNullAreaWave_chart hφ p hx

variable [MeasurableSpace M] [BorelSpace M]
theorem actualNullAreaWave_integrable {φ : M → ℝ}
    (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ) (hK : HasCompactSupport φ) :
    Integrable (H.actualNullAreaWave φ) H.actualLorentzVolume := by
  have hV : HasCompactSupport (H.actualNullAreaWave φ) := by
    change IsCompact (closure (support (H.actualNullAreaWave φ)))
    exact hK.of_isClosed_subset isClosed_closure
      (closure_minimal H.actualNullAreaWave_support isClosed_closure)
  let _ : IsLocallyFiniteMeasure H.actualLorentzVolume := H.actualLorentzVolume_locallyFinite
  exact (H.actualNullAreaWave_continuous hφ).integrable_of_hasCompactSupport hV

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualNullAreaWave_continuous
#print axioms EMClassification.ClassificationInput.actualNullAreaWave_integrable
