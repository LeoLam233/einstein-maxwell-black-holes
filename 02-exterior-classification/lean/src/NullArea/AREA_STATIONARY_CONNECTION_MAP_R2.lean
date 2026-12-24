import NULL_AREA_WAVE_ISOMETRY
import GEODESIC_ACTUAL_STATIONARY_ACCELERATION_R4

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

/-- The full connection transformation follows from an actual
written metric isometry, by comparing diagonal accelerations and
polarizing. This applies to the original stationary flow. -/
theorem writtenIsometry_connection_map {G G' : Cov2}
    {F : SpaceTimeModel → SpaceTimeModel} {z : SpaceTimeModel}
    (hi : WrittenIsometryAt G G' F z)
    (hC : MetricConnectionAt G z) (hC' : MetricConnectionAt G' (F z))
    (hg : MetricJetAt G z) (hd : (G z).det ≠ 0)
    (hg' : MetricJetAt G' (F z)) (hd' : (G' (F z)).det ≠ 0)
    (hs : ∀ u v, chartB G' (F z) u v = chartB G' (F z) v u)
    (hSur : Surjective (fderiv ℝ F z))
    (hND : ∀ a b : SpaceTimeModel, (∀ w, chartB G' (F z) w a = chartB G' (F z) w b) → a = b) :
    ConnectionMap G G' F z := by
  apply connection_of_diagonal hi.smooth hC hC'
  intro v
  apply hND
  intro w
  obtain ⟨u,rfl⟩ := hSur w
  have hm := hi.spray_pair hg hd hg' hd' hs u v
  have ht := hi.pair u (chartGamma G z v v)
  rw [chartGamma_geodesic,map_neg,neg_neg] at hm
  exact hm.trans ht.symm

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

theorem stationWrite_connection_at (t : ℝ) (p q : M) {z : SpaceTimeModel}
    (hp : z ∈ (extChartAt STModel p).target)
    (hq : H.flow.eval t ((extChartAt STModel p).symm z) ∈ (extChartAt STModel q).source) :
    ConnectionMap (coordTensor H.g p) (coordTensor H.g q) (H.stationWrite t p q) z := by
  let x := (extChartAt STModel p).symm z
  let y := H.flow.eval t x
  let F := H.stationWrite t p q
  have hx : x ∈ (extChartAt STModel p).source := (extChartAt STModel p).map_target hp
  have hy : F z ∈ (extChartAt STModel q).target := (extChartAt STModel q).map_source hq
  have hi := H.stationWrite_isometry t p q hp hq
  have hSur : Surjective (fderiv ℝ F z) := by
    intro v
    obtain ⟨w,hw⟩ := (H.framePush_bijective t x).2 (chartBackward q y v)
    refine ⟨chartForward p x w,?_⟩
    change fderiv ℝ (H.stationWrite t p q) z (chartForward p x w) = v
    rw [H.stationWrite_derivative t p q hp hq]
    have hxcoord : (extChartAt STModel p) x = z := (extChartAt STModel p).right_inv hp
    have hBack : mfderiv STModel STModel (extChartAt STModel p).symm z (chartForward p x w) = w := by
      rw [← hxcoord]
      exact chartBackward_forward p x hx w
    rw [hBack]
    change chartForward q y (H.framePush t x w) = v
    rw [hw,chartForward_backward q y hq]
  obtain ⟨hg,hd,_⟩ := actualRegularWrittenMetric H.g H.g_smooth H.lorentz p (Subset.refl _) _ hp
  obtain ⟨hg',hd',hs⟩ := actualRegularWrittenMetric H.g H.g_smooth H.lorentz q (Subset.refl _) _ hy
  exact writtenIsometry_connection_map hi
    (actualMetricConnectionAt H.g H.g_smooth H.lorentz p z hp)
    (actualMetricConnectionAt H.g H.g_smooth H.lorentz q (F z) hy)
    hg hd hg' hd' hs hSur (fun a b h => by
      apply H.chartNondegenerate q hq
      intro w
      exact h (chartForward q y w))

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.writtenIsometry_connection_map
#print axioms EMClassification.ClassificationInput.stationWrite_connection_at
