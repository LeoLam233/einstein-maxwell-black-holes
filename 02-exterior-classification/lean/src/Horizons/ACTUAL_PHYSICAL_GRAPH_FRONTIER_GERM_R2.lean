import TOD6_ACTUAL_HORIZON_GEOMETRIC_GRAPH_BOX_R2
import TOD6_HORIZON_LOWER_SUBGRAPH_FRONTIER_R2
import NULL_AREA_LOCAL_FRONTIER_PULLBACK_R2

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The zero set of the same C30R lower graph is the true closed
future horizon, in the full original local chart, including the
ordinary boundary itself rather than only the strict exterior. -/
theorem ClassificationInput.ActualHorizonGraphBox.actual_closed_horizon_same_graph_frontier
    {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}
    (D : H.ActualHorizonGraphBox p V) :
    let z := extChartAt STModel p p
    let J := fluxBoxFrame 1 (by norm_num)
    ∀ᶠ y : ℝ × SpaceModel in 𝓝 0,
      (extChartAt STModel p).symm (z+D.L (J y)) ∈ H.HplusClosed ↔ y.1 = D.b y.2 := by
  dsimp only
  let e := extChartAt STModel p
  let z := e p
  let J := fluxBoxFrame 1 (by norm_num)
  let F : ℝ × SpaceModel → SpaceTimeModel := fun y => z+D.L (J y)
  let Φ := e.symm ∘ F
  let B := J ⁻¹' ball (0:SpaceTimeModel) D.R
  let Q := chronoPast H.g H.timeDirection H.saturatedEnd
  let W : Set (ℝ × SpaceModel) := {y | y.1 < D.b y.2}
  have hB : IsOpen B := isOpen_ball.preimage J.continuous
  have hB₀ : (0:ℝ × SpaceModel) ∈ B := by
    change J 0 ∈ ball 0 D.R
    rw [map_zero]
    exact mem_ball_self D.radius_pos
  have hQ : IsOpen Q := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨q,hq,hyq⟩
    exact Filter.mem_of_superset ((chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz
      H.timeDirection H.direction_continuous H.timelike_direction q).mem_nhds hyq)
      (fun x hx => ⟨q,hq,hx⟩)
  have hW : IsOpen W := isOpen_lt continuous_fst (D.lip.continuous.comp continuous_snd)
  have hMap : MapsTo F B e.target := fun y hy => D.written_box (J y) (ball_subset_closedBall hy)
  have hΦ : ContinuousOn Φ B :=
    (continuousOn_extChartAt_symm p).comp ((continuous_const.add (D.L.continuous.comp J.continuous)).continuousOn) hMap
  have hOpen (U : Set (ℝ × SpaceModel)) (hU : U ⊆ B) (hUo : IsOpen U) :
      IsOpen (Φ '' U) := by
    apply nullArea_actualGraphBox_isOpen_image p D.L.symm z 1 (by norm_num) hUo
    simpa only [ContinuousLinearEquiv.symm_symm] using hMap.mono_left hU
  have hRead : B ∩ Φ ⁻¹' Q = B ∩ W := by
    ext y
    change y ∈ B ∧ Φ y ∈ Q ↔ y ∈ B ∧ y.1 < D.b y.2
    refine and_congr_right (fun hy => ?_)
    have hj := nullArea_fluxBoxFrame_one_coords y.1 y.2
    change (J y) 0 = y.1 ∧ nullAreaGraphProjection (J y) = y.2 at hj
    simpa only [Φ,F,Function.comp_apply,hj.1,hj.2,Q] using
      D.past_graph (J y) (ball_subset_closedBall hy)
  have hi (U : Set (ℝ × SpaceModel)) (_ : U ⊆ B) (hU : IsOpen U) : IsOpen (id '' U) := by
    simpa only [image_id] using hU
  filter_upwards [hB.mem_nhds hB₀] with y hy
  have h := localOpen_frontier_pullback hB hQ hΦ hOpen hy
  have g := localOpen_frontier_pullback (f:=id) hB hW continuous_id.continuousOn hi hy
  change y ∈ frontier (B ∩ W) ↔ y ∈ frontier W at g
  rw [hRead] at h
  have hw := horizon_lower_subgraph_frontier D.b D.lip.continuous
  change Φ y ∈ frontier Q ↔ y.1 = D.b y.2
  exact h.symm.trans (g.trans (by rw [show W = {p : ℝ × SpaceModel | p.1 < D.b p.2} from rfl,hw]; rfl))

end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.actual_closed_horizon_same_graph_frontier
