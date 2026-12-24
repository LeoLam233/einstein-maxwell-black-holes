import TOD6_ACTUAL_VISIBLE_FUTURE_HORIZON_DOC_GRAPH_R3
import TOD6_ACTUAL_DISTRIBUTION_AFFINE_GRAPH_FLUX_R2

open Set Filter Function MeasureTheory
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

theorem actual_horizon_past_graph_near_center
    {p : M} (hpI : p ∈ chronoFuture H.g H.timeDirection H.saturatedEnd)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (b : SpaceModel → ℝ) :
    let e := extChartAt STModel p
    let z := e p
    let X := fun y : SpaceTimeModel => e.symm (z+L y)
    (∀ᶠ u : ℝ × SpaceModel in 𝓝 (0,0),
      X (fluxBoxFrame 1 (by norm_num) u) ∈ H.outside ↔ u.1 < b u.2) →
    ∀ᶠ y : SpaceTimeModel in 𝓝 0,
      z+L y ∈ e.target ∧
      (X y ∈ chronoPast H.g H.timeDirection H.saturatedEnd ↔ y 0 < b (nullAreaGraphProjection y)) := by
  dsimp only
  intro hSide
  let e := extChartAt STModel p
  let z := e p
  let F := fun y : SpaceTimeModel => z+L y
  let X := e.symm ∘ F
  let J := fluxBoxFrame 1 (by norm_num)
  have hz : z ∈ e.target := e.map_source (mem_extChartAt_source p)
  have hF₀ : F 0 = z := by simp [F]
  have hX₀ : X 0 = p := by
    change e.symm (F 0) = p
    rw [hF₀]
    exact e.left_inv (mem_extChartAt_source p)
  have hFc : Continuous F := continuous_const.add L.continuous
  have hC₀ : ContinuousAt e.symm (F 0) := by
    rw [hF₀]
    exact (continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds hz)
  have hXc : ContinuousAt X 0 := hC₀.comp hFc.continuousAt
  have hI : IsOpen (chronoFuture H.g H.timeDirection H.saturatedEnd) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨q,hq,hqx⟩
    exact mem_of_superset ((chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction q).mem_nhds hqx) (fun y hy => ⟨q,hq,hy⟩)
  have hFn : ∀ᶠ y : SpaceTimeModel in 𝓝 0, F y ∈ e.target :=
    hFc.continuousAt.tendsto.eventually (by rw [hF₀]; exact (isOpen_extChartAt_target p).mem_nhds hz)
  have hXn : ∀ᶠ y : SpaceTimeModel in 𝓝 0, X y ∈ chronoFuture H.g H.timeDirection H.saturatedEnd :=
    hXc.tendsto.eventually (by rw [hX₀]; exact hI.mem_nhds hpI)
  have hJn : Tendsto (J.symm : SpaceTimeModel → ℝ×SpaceModel) (𝓝 0) (𝓝 (0,0)) := by
    change Tendsto J.symm (𝓝 0) (𝓝 (0 : ℝ×SpaceModel))
    simpa only [map_zero] using (J.symm.continuous.continuousAt (x:=(0 : SpaceTimeModel))).tendsto
  filter_upwards [hFn,hXn,hJn.eventually hSide] with y hFy hXy hSy
  refine ⟨hFy,?_⟩
  change X (J (J.symm y)) ∈ H.outside ↔ (J.symm y).1 < b (J.symm y).2 at hSy
  rw [J.apply_symm_apply] at hSy
  have hProj : (J.symm y).2 = nullAreaGraphProjection y := by
    ext i
    rw [(nullArea_fluxBoxFrame_one_symm_coords y).2, nullAreaGraphProjection_apply]
  rw [(nullArea_fluxBoxFrame_one_symm_coords y).1,hProj] at hSy
  change (X y ∈ chronoPast H.g H.timeDirection H.saturatedEnd ∧
    X y ∈ chronoFuture H.g H.timeDirection H.saturatedEnd) ↔ _ at hSy
  change (X y ∈ chronoPast H.g H.timeDirection H.saturatedEnd) ↔ _
  simpa only [hXy,and_true] using hSy

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_past_graph_near_center