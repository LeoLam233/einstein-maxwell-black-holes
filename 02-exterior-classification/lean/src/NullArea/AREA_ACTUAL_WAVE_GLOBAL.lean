import NULL_AREA_ACTUAL_STATIONARY_WAVE
import NULL_AREA_CHART_TEST_SUPPORT_R3

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- The tested wave scalar on the original spacetime. The centered
chart is only an implementation choice, removed by the next lemma. -/
def actualNullAreaWave (φ : M → ℝ) (x : M) : ℝ :=
  nullAreaChartWave (coordTensor H.g x) (φ ∘ (extChartAt STModel x).symm) (extChartAt STModel x x)

theorem actualNullAreaWave_chart {φ : M → ℝ} (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ)
    (p : M) {x : M} (hx : x ∈ (extChartAt STModel p).source) :
    H.actualNullAreaWave φ x =
      nullAreaChartWave (coordTensor H.g p) (φ ∘ (extChartAt STModel p).symm) (extChartAt STModel p x) := by
  let e := extChartAt STModel x
  have hs : x ∈ e.source := mem_extChartAt_source x
  have hq : H.flow.eval 0 (e.symm (e x)) ∈ (extChartAt STModel p).source := by
    rw [e.left_inv hs,H.flow.zero]
    exact hx
  have hw := H.stationWrite_wave_at 0 x p (e.map_source hs) hq hφ
  have he : H.stationWrite 0 x p (e x) = extChartAt STModel p x := by
    unfold stationWrite
    change extChartAt STModel p (H.flow.eval 0 (e.symm (e x))) = _
    rw [e.left_inv hs,H.flow.zero]
  have hid : φ ∘ H.flow.eval 0 = φ := funext fun y => congrArg φ (H.flow.zero y)
  rw [he,hid] at hw
  exact hw.symm

theorem actualNullAreaWave_stationary {φ : M → ℝ}
    (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ) (t : ℝ) (x : M) :
    H.actualNullAreaWave (φ ∘ H.flow.eval t) x = H.actualNullAreaWave φ (H.flow.eval t x) := by
  let e := extChartAt STModel x
  let y := H.flow.eval t x
  let e' := extChartAt STModel y
  have hs : x ∈ e.source := mem_extChartAt_source x
  have hq : H.flow.eval t (e.symm (e x)) ∈ e'.source := by
    rw [e.left_inv hs]
    exact mem_extChartAt_source y
  have hw := H.stationWrite_wave_at t x y (e.map_source hs) hq hφ
  have he : H.stationWrite t x y (e x) = e' y := by
    unfold stationWrite
    change e' (H.flow.eval t (e.symm (e x))) = _
    rw [e.left_inv hs]
  rw [he] at hw
  exact hw.symm

theorem actualNullAreaWave_support {φ : M → ℝ} :
    support (H.actualNullAreaWave φ) ⊆ tsupport φ := by
  intro x hx
  by_contra hh
  let e := extChartAt STModel x
  have hs : x ∈ e.source := mem_extChartAt_source x
  have hc : ContinuousAt e.symm (e x) :=
    (continuousOn_extChartAt_symm x).continuousAt ((isOpen_extChartAt_target x).mem_nhds (e.map_source hs))
  have hg : φ ∘ e.symm =ᶠ[𝓝 (e x)] (0 : SpaceTimeModel → ℝ) := by
    have hφ := notMem_tsupport_iff_eventuallyEq.mp hh
    have h' : φ =ᶠ[𝓝 (e.symm (e x))] (0 : M → ℝ) := by
      rw [e.left_inv hs]
      exact hφ
    exact hc.eventually h'
  have hsg : e x ∉ tsupport (φ ∘ e.symm) := notMem_tsupport_iff_eventuallyEq.mpr hg
  exact hsg ((nullArea_chartTest_support (coordTensor H.g x) (φ ∘ e.symm)).2 hx)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualNullAreaWave_chart
#print axioms EMClassification.ClassificationInput.actualNullAreaWave_stationary
#print axioms EMClassification.ClassificationInput.actualNullAreaWave_support
