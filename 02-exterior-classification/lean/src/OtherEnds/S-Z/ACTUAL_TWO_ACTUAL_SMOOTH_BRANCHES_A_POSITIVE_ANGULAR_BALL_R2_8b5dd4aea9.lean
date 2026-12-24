import TOD6_OTHER_END_ACTUAL_THE_REAL_OLD_EDGE_SWITCH_ACROSS_THE_CLOSED_CORNER_GATE_PRESERVES_THE_LARGER_OF_THE_TWO_ORIGINAL_BRANCH_LIPSCHITZ_CONSTANTS_ON_EACH_CONVEX_ANGULAR_BALL_R5
import Mathlib.Analysis.Calculus.ContDiff.RCLike
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem three_actual_smooth_angular_germs_with_two_branch_maps_agreeing_on_the_same_zero_height_germ_give_one_uniform_lipschitz_section_on_a_positive_open_ball_with_no_regularity_of_the_switch_set {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x:E) (d:E→ℝ) (A B:E→F) (ds:ContDiffAt ℝ 1 d x) (as':ContDiffAt ℝ 1 A x) (bs':ContDiffAt ℝ 1 B x)
    (same:∀ᶠ w in 𝓝 x,d w=0→A w=B w):
    ∃(r:ℝ)(K:NNReal),0<r ∧ LipschitzOnWith K (fun y=>if d y≤0 then A y else B y) (ball x r):=by
  obtain ⟨a,U,un,la⟩:=as'.exists_lipschitzOnWith
  obtain ⟨b,V,vn,lb⟩:=bs'.exists_lipschitzOnWith
  obtain ⟨_,W,wn,ld⟩:=ds.exists_lipschitzOnWith
  have uEv:∀ᶠ y in 𝓝 x,y∈U:=un
  have vEv:∀ᶠ y in 𝓝 x,y∈V:=vn
  have wEv:∀ᶠ y in 𝓝 x,y∈W:=wn
  obtain ⟨r,rp,w⟩:=Metric.nhds_basis_ball.mem_iff.mp (uEv.and (vEv.and (wEv.and same)))
  let K:=max a b
  have lA:LipschitzOnWith K A (ball x r):=by
    refine lipschitzOnWith_iff_dist_le_mul.mpr (fun i hi j hj=>(la.dist_le_mul i (w hi).1 j (w hj).1).trans ?_)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show a≤K from le_max_left a b)) dist_nonneg
  have lB:LipschitzOnWith K B (ball x r):=by
    refine lipschitzOnWith_iff_dist_le_mul.mpr (fun i hi j hj=>(lb.dist_le_mul i (w hi).2.1 j (w hj).2.1).trans ?_)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show b≤K from le_max_right a b)) dist_nonneg
  have dc:ContinuousOn d (ball x r):=ld.continuousOn.mono (fun i hi=>(w hi).2.2.1)
  exact ⟨r,K,rp,two_original_edge_branches_on_a_convex_angular_chart_glue_across_the_shared_true_switch_without_a_loss_in_their_larger_lipschitz_constant (convex_ball x r) d dc A B K lA lB (fun y hy=>(w hy).2.2.2)⟩
end
end EMClassification
#print axioms EMClassification.three_actual_smooth_angular_germs_with_two_branch_maps_agreeing_on_the_same_zero_height_germ_give_one_uniform_lipschitz_section_on_a_positive_open_ball_with_no_regularity_of_the_switch_set
