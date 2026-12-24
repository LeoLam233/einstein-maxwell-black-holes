import TOD4_GRAPH_LAPSE_NO_ZERO_CLUSTER_R2
import NULL_AREA_PAST_BOX_FRONTIER_R4

/-! The nested-closure zero-lapse set really uses sequences of
actual graph points with base and height convergence. Its converse
is what transfers the higher point from the stationary limit patch. -/
namespace EMClassification.Tod4
open Set Filter
open scoped Topology
noncomputable section

variable {B : Type*} [PseudoMetricSpace B]

theorem graphZeroLapseHeights_approximate
    (u L : ℕ → B → ℝ) (ε : ℕ → ℝ) (x : B) (h : ℝ)
    (hh : h ∈ graphZeroLapseHeights u L ε x) (δ : ℝ) (hδ : 0 < δ) (k : ℕ) :
    ∃ n ≥ k, ∃ y : B, dist (y,u n y) (x,h) < δ ∧ L n y ≤ ε k := by
  obtain ⟨z,hz,hD⟩ := Metric.mem_closure_iff.mp (hh k) δ hδ
  rcases hz with ⟨n,hn,hHeight,hL⟩
  exact ⟨n,hn,z.1,by simpa only [←hHeight,Prod.eta,dist_comm] using hD,hL⟩

theorem graphZeroLapseHeights_sequence
    (u L : ℕ → B → ℝ) (ε : ℕ → ℝ)
    (hε : ∀ k, 0 < ε k) (hεt : Tendsto ε atTop (𝓝 0))
    (hPos : ∀ k y, 0 ≤ L k y) (x : B) (h : ℝ)
    (hh : h ∈ graphZeroLapseHeights u L ε x) :
    ∃ n : ℕ → ℕ, ∃ y : ℕ → B, (∀ k, k ≤ n k) ∧ Tendsto n atTop atTop ∧
      Tendsto (fun k => (y k,u (n k) (y k))) atTop (𝓝 (x,h)) ∧
      Tendsto (fun k => L (n k) (y k)) atTop (𝓝 0) := by
  choose n hn y hy hL using fun k : ℕ =>
    graphZeroLapseHeights_approximate u L ε x h hh (ε k) (hε k) k
  refine ⟨n,y,hn,?_,?_,?_⟩
  · exact tendsto_atTop.2 (fun k => (eventually_ge_atTop k).mono (fun j hj => hj.trans (hn j)))
  · rw [Metric.tendsto_atTop]
    intro δ hδ
    have hq := hεt.eventually (Iio_mem_nhds hδ)
    obtain ⟨k,hk⟩ := eventually_atTop.1 hq
    exact ⟨k,fun j hj => (hy j).trans (hk j hj)⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hεt
      (fun k => hPos _ _) hL

theorem graphZeroLapseHeights_of_actual_sequence
    (u L : ℕ → B → ℝ) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (x : B) (h : ℝ) (n : ℕ → ℕ) (y : ℕ → B)
    (hn : Tendsto n atTop atTop)
    (hy : Tendsto (fun k => (y k,u (n k) (y k))) atTop (𝓝 (x,h)))
    (hL : Tendsto (fun k => L (n k) (y k)) atTop (𝓝 0)) :
    h ∈ graphZeroLapseHeights u L ε x := by
  intro k
  apply Metric.mem_closure_iff.mpr
  intro δ hδ
  have hNear := hy.eventually (Metric.ball_mem_nhds (x,h) hδ)
  have hSmall := hL.eventually (Iio_mem_nhds (hε k))
  have H : ∀ᶠ j in atTop, (y j,u (n j) (y j)) ∈ graphLateSmallLapse u L ε k ∧
      dist (x,h) (y j,u (n j) (y j)) < δ := by
    filter_upwards [(tendsto_atTop.1 hn) k,hNear,hSmall] with j hj hY hJ
    refine ⟨⟨n j,hj,rfl,?_⟩,?_⟩
    · exact hJ.le
    · simpa only [Metric.mem_ball,dist_comm] using hY
  obtain ⟨j,hj,hDist⟩ := H.exists
  exact ⟨(y j,u (n j) (y j)),hj,hDist⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.graphZeroLapseHeights_approximate
#print axioms EMClassification.Tod4.graphZeroLapseHeights_sequence
#print axioms EMClassification.Tod4.graphZeroLapseHeights_of_actual_sequence