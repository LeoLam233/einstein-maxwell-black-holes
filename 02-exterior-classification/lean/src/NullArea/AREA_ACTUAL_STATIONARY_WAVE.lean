import NULL_AREA_STATIONARY_CONNECTION_MAP_R2
import NULL_AREA_CHART_GRADIENT_JET_R3
import NULL_AREA_ACTUAL_TEST_WRITE_R2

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

theorem stationWrite_surjective (t : ℝ) (p q : M) {z : SpaceTimeModel}
    (hp : z ∈ (extChartAt STModel p).target)
    (hq : H.flow.eval t ((extChartAt STModel p).symm z) ∈ (extChartAt STModel q).source) :
    Surjective (fderiv ℝ (H.stationWrite t p q) z) := by
  let x := (extChartAt STModel p).symm z
  let y := H.flow.eval t x
  have hx : x ∈ (extChartAt STModel p).source := (extChartAt STModel p).map_target hp
  intro v
  obtain ⟨w,hw⟩ := (H.framePush_bijective t x).2 (chartBackward q y v)
  refine ⟨chartForward p x w,?_⟩
  rw [H.stationWrite_derivative t p q hp hq]
  have hxcoord : (extChartAt STModel p) x = z := (extChartAt STModel p).right_inv hp
  have hBack : mfderiv STModel STModel (extChartAt STModel p).symm z (chartForward p x w) = w := by
    rw [← hxcoord]
    exact chartBackward_forward p x hx w
  rw [hBack]
  change chartForward q y (H.framePush t x w) = v
  rw [hw,chartForward_backward q y hq]

/-- The original stationary isometry preserves the actual test wave
in any pair of regular written charts. At time zero the same
identity compares any two ordinary physical charts. -/
theorem stationWrite_wave_at (t : ℝ) (p q : M) {z : SpaceTimeModel}
    (hp : z ∈ (extChartAt STModel p).target)
    (hq : H.flow.eval t ((extChartAt STModel p).symm z) ∈ (extChartAt STModel q).source)
    {φ : M → ℝ} (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ) :
    nullAreaChartWave (coordTensor H.g q) (φ ∘ (extChartAt STModel q).symm)
      (H.stationWrite t p q z) =
    nullAreaChartWave (coordTensor H.g p) ((φ ∘ H.flow.eval t) ∘ (extChartAt STModel p).symm) z := by
  let e := extChartAt STModel p
  let e' := extChartAt STModel q
  let Y := H.flow.eval t ∘ e.symm
  let F := H.stationWrite t p q
  have hY : ContinuousAt Y z :=
    (H.metric_stationary t).1.continuous.continuousAt.comp
      ((continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds hp))
  have hQ : F z ∈ e'.target := e'.map_source hq
  have hPjet := actualRegularWrittenMetric H.g H.g_smooth H.lorentz p (Subset.refl _) z hp
  have hQjet := actualRegularWrittenMetric H.g H.g_smooth H.lorentz q (Subset.refl _) (F z) hQ
  have hpφ : ContMDiff STModel 𝓘(ℝ) ∞ (φ ∘ H.flow.eval t) :=
    hφ.comp (H.metric_stationary t).1
  have hpG := nullArea_chartGradient_differentiableAt (coordTensor H.g p)
    hPjet.1 hPjet.2.1 (nullArea_actualTestWrite_smooth hpφ p hp)
  have hqG := nullArea_chartGradient_differentiableAt (coordTensor H.g q)
    hQjet.1 hQjet.2.1 (nullArea_actualTestWrite_smooth hφ q hQ)
  have hsur := H.stationWrite_surjective t p q hp hq
  have hin := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=(fderiv ℝ F z).toLinearMap) rfl).mpr hsur
  let J := (LinearEquiv.ofBijective (fderiv ℝ F z).toLinearMap ⟨hin,hsur⟩).toContinuousLinearEquiv
  refine nullAreaChartWave_isometry (H.stationWrite_isometry t p q hp hq).smooth
    (H.stationWrite_connection_at t p q hp hq) hpG hqG J rfl ?_
  filter_upwards [(isOpen_extChartAt_target p).eventually_mem hp,
    hY.eventually ((isOpen_extChartAt_source q).eventually_mem hq)] with u hu hu'
  have hv : F u ∈ e'.target := e'.map_source hu'
  have hPu := actualRegularWrittenMetric H.g H.g_smooth H.lorentz p (Subset.refl _) u hu
  have hQu := actualRegularWrittenMetric H.g H.g_smooth H.lorentz q (Subset.refl _) (F u) hv
  refine ⟨H.stationWrite_isometry t p q hu hu',
    (nullArea_actualTestWrite_smooth hφ q hv).differentiableAt (by decide),
    H.actualTestWrite_stationary_germ φ t hu hu',
    isUnit_iff_ne_zero.mpr hPu.2.1,isUnit_iff_ne_zero.mpr hQu.2.1,
    H.stationWrite_surjective t p q hu hu',?_⟩
  intro a b hab
  apply H.chartNondegenerate q hu'
  intro w
  exact hab (chartForward q (Y u) w)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.stationWrite_surjective
#print axioms EMClassification.ClassificationInput.stationWrite_wave_at
