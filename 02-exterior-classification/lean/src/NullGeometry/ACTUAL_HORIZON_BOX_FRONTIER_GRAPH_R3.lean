import TOD6_HORIZON_ACTUAL_GRAPH_DEFINING_TEST_FLUX_R2
import TOD6_ACTUAL_HORIZON_GEOMETRIC_GRAPH_BOX_R2
import TOD6_HORIZON_LOCAL_FRONTIER_TRANSPORT_R2

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput.ActualHorizonGraphBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}

theorem actual_box_horizon_frontier_exact_graph (D : H.ActualHorizonGraphBox p V)
    (u : ℝ × SpaceModel) (hu : fluxBoxFrame 1 (by norm_num) u ∈ ball (0:SpaceTimeModel) D.R) :
    let z := extChartAt STModel p p
    (extChartAt STModel p).symm (z+D.L (fluxBoxFrame 1 (by norm_num) u)) ∈ H.HplusClosed ↔
      u.1 = D.b u.2 := by
  dsimp only
  let P := chronoPast H.g H.timeDirection H.saturatedEnd
  let Q := {w : ℝ × SpaceModel | w.1 < D.b w.2}
  let e := extChartAt STModel p
  let z := e p
  let J := fluxBoxFrame 1 (by norm_num)
  let F := fun w : ℝ × SpaceModel => z+D.L (J w)
  let f := fun w : ℝ × SpaceModel => e.symm (F w)
  let g := fun m : M => J.symm (D.L.symm (e m-z))
  have hJ : Continuous F := continuous_const.add (D.L.continuous.comp J.continuous)
  have hFu : F u ∈ e.target := D.written_box _ (ball_subset_closedBall hu)
  have hSource : f u ∈ e.source := e.map_target hFu
  have hG : g (f u) = u := by
    unfold g f F
    rw [e.right_inv hFu,add_sub_cancel_left,D.L.symm_apply_apply,J.symm_apply_apply]
  have hf : Tendsto f (𝓝 u) (𝓝 (f u)) :=
    ((continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds hFu)).tendsto.comp
      hJ.continuousAt.tendsto
  have hg : Tendsto g (𝓝 (f u)) (𝓝 u) := by
    have hc := (continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds hSource)
    have hh : ContinuousAt (fun w : SpaceTimeModel => J.symm (D.L.symm (w-z))) (e (f u)) :=
      (J.symm.continuous.comp (D.L.symm.continuous.comp (continuous_id.sub continuous_const))).continuousAt
    have h := (hh.comp hc).tendsto
    change Tendsto g (𝓝 (f u)) (𝓝 (g (f u))) at h
    rwa [hG] at h
  have hInv : f ∘ g =ᶠ[𝓝 (f u)] id := by
    filter_upwards [(isOpen_extChartAt_source p).eventually_mem hSource] with m hm
    change e.symm (z+D.L (J (J.symm (D.L.symm (e m-z))))) = m
    rw [J.apply_symm_apply,D.L.apply_symm_apply,add_comm z,sub_add_cancel,e.left_inv hm]
  have hPOpen : IsOpen P := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨q,hq,hyq⟩
    exact mem_of_superset ((chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction q).mem_nhds hyq) (fun m hm => ⟨q,hq,hm⟩)
  have hQOpen : IsOpen Q := isOpen_lt continuous_fst (D.lip.continuous.comp continuous_snd)
  have hSide : ∀ᶠ w in 𝓝 u, f w ∈ P ↔ w ∈ Q := by
    filter_upwards [J.continuous.continuousAt.eventually (isOpen_ball.mem_nhds hu)] with w hw
    have h := D.past_graph (J w) (ball_subset_closedBall hw)
    simpa only [f,F,P,Q,J,Set.mem_ofPred_eq,(nullArea_fluxBoxFrame_one_coords w.1 w.2).1,
      (nullArea_fluxBoxFrame_one_coords w.1 w.2).2] using h
  have hFr := horizon_frontier_congr_of_local_inverse f g hQOpen hPOpen rfl hf hg hInv hSide
  change f u ∈ frontier P ↔ u.1 = D.b u.2
  rw [← hFr]
  change u ∈ frontier {w : ℝ × SpaceModel | w.1 < D.b w.2} ↔ u.1 = D.b u.2
  rw [horizon_lower_subgraph_frontier D.b D.lip.continuous]
  rfl

end ClassificationInput.ActualHorizonGraphBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.actual_box_horizon_frontier_exact_graph
