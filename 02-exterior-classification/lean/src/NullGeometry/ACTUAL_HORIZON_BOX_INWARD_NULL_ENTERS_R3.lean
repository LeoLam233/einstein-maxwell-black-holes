import TOD6_ACTUAL_HORIZON_GEOMETRIC_GRAPH_BOX_R2
import TOD6_HORIZON_ACTUAL_GRAPH_DEFINING_TEST_FLUX_R2
import GEODESIC_ACTUAL_CORNER_COVECTORS

open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput.ActualHorizonGraphBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}

theorem actual_box_inward_null_ray_enters_exterior
    (D : H.ActualHorizonGraphBox p V) (γ : ℝ → SpaceTimeModel) (n : SpaceTimeModel)
    (hγ : HasDerivAt γ n 0) (hBall : γ 0 ∈ ball (0:SpaceTimeModel) D.R)
    (hR : DifferentiableAt ℝ (horizonActualGraphDefining D.b) (γ 0))
    (hR₀ : horizonActualGraphDefining D.b (γ 0) = 0)
    (hN : fderiv ℝ (horizonActualGraphDefining D.b) (γ 0) n < 0)
    (hVis : (extChartAt STModel p).symm (extChartAt STModel p p + D.L (γ 0)) ∈
      chronoFuture H.g H.timeDirection H.saturatedEnd) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),
      (extChartAt STModel p).symm (extChartAt STModel p p + D.L (γ s)) ∈ H.outside := by
  let F := fun y : SpaceTimeModel => (extChartAt STModel p).symm (extChartAt STModel p p + D.L y)
  let r := horizonActualGraphDefining D.b
  have hNeg : ∀ᶠ s in 𝓝[>] 0, r (γ s) < 0 :=
    actual_negative_to_right (hR.hasFDerivAt.comp_hasDerivAt 0 hγ) hR₀ hN
  have hy0 := D.written_box (γ 0) (ball_subset_closedBall hBall)
  have hC : Continuous (fun y : SpaceTimeModel => extChartAt STModel p p + D.L y) :=
    continuous_const.add D.L.continuous
  have hZ := (continuousOn_extChartAt_symm p).continuousAt
    ((isOpen_extChartAt_target p).mem_nhds hy0)
  have hFC : ContinuousAt F (γ 0) :=
    hZ.tendsto.comp (hC.continuousAt (x := γ 0)).tendsto
  let I := chronoFuture H.g H.timeDirection H.saturatedEnd
  have hI : IsOpen I := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨q,hq,hqy⟩
    exact mem_of_superset ((chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction q).mem_nhds hqy) (fun m hm => ⟨q,hq,hm⟩)
  have hFuture : ∀ᶠ s in 𝓝[>] 0, F (γ s) ∈ I :=
    ((hFC.tendsto.comp hγ.continuousAt.tendsto).eventually (hI.mem_nhds hVis)).filter_mono nhdsWithin_le_nhds
  have hBox : ∀ᶠ s in 𝓝[>] 0, γ s ∈ ball (0:SpaceTimeModel) D.R :=
    (hγ.continuousAt.tendsto.eventually (isOpen_ball.mem_nhds hBall)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hNeg,hFuture,hBox] with s hs hF hB
  have hs' : γ s 0 < D.b (nullAreaGraphProjection (γ s)) :=
    sub_neg.mp hs
  exact ⟨(D.past_graph (γ s) (ball_subset_closedBall hB)).mpr hs',hF⟩

end ClassificationInput.ActualHorizonGraphBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.actual_box_inward_null_ray_enters_exterior
