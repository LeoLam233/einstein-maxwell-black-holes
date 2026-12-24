import TOD6_HORIZON_GENERATOR_ACTUAL_SLICE_HEIGHT_SLAB_GERM
open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500

theorem actual_exact_height_read_in_one_ambient_neighborhood_of_a_genuine_slice_point_yields_the_C2_open_product_slab
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A:Set (E×ℝ)) (p:E×ℝ) (h:E→ℝ) (hc:ContDiffAt ℝ 2 h p.1)
    (hR:∀ᶠ q in 𝓝 p,q∈A ↔ q.2=h q.1):Nonempty (HorizonActualSliceHeightGerm A p):=by
  obtain ⟨K,hK,hCK⟩:=hc.contDiffOn (m:=2) le_rfl (by simp)
  obtain ⟨O,hOK,hOo,hpO⟩:=_root_.mem_nhds_iff.mp hK
  obtain ⟨δ,hδ,hBall⟩:=Metric.mem_nhds_iff.mp hR
  let U:=ball p.1 δ ∩ O
  let J:=ball p.2 δ
  refine ⟨⟨U,J,h,isOpen_ball.inter hOo,isOpen_ball,⟨mem_ball_self hδ,hpO⟩,mem_ball_self hδ,
    hCK.mono (fun _ hu=>hOK hu.2),?_⟩⟩
  intro y hy r hr
  have hPair:(y,r)∈ball p δ:=by
    change dist (y,r) p<δ
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨hy.1,hr⟩
  exact hBall hPair
end
end EMClassification
#print axioms EMClassification.actual_exact_height_read_in_one_ambient_neighborhood_of_a_genuine_slice_point_yields_the_C2_open_product_slab
