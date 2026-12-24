import TOD6_OTHER_END_ACTUAL_ON_EACH_ACTUAL_SELECTED_DOUBLE_HORIZON_SHEET_THE_ORIGINAL_ANGULAR_FOOT_AND_THE_NEGATIVE_RETURN_CLOCK_FORM_GENUINE_RECIPROCAL_SMOOTH_COORDINATES_FOR_THE_FLOW_OUT_OF_THE_REAL_COMMON_CORNER_R2
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.IntermediateValue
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

theorem two_original_edge_branches_on_a_convex_angular_chart_glue_across_the_shared_true_switch_without_a_loss_in_their_larger_lipschitz_constant
    {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace F] {U:Set E}
    (conv:Convex ℝ U) (h:E→ℝ) (hc:ContinuousOn h U) (A B:E→F) (K:NNReal)
    (la:LipschitzOnWith K A U) (lb:LipschitzOnWith K B U) (glue:∀x∈U,h x=0→A x=B x):
    LipschitzOnWith K (fun x=>if h x≤0 then A x else B x) U:=by
  have cross(x:E)(hx:x∈U)(y:E)(hy:y∈U)(le:h x≤0)(ge:0≤h y):dist (A x) (B y)≤K*dist x y:=by
    let L:ℝ→E:=fun s=>AffineMap.lineMap x y s
    have maps:MapsTo L (Icc (0:ℝ) 1) U:=fun _ t=>conv.lineMap_mem hx hy t
    have cont:Continuous L:=by
      change Continuous (fun s:ℝ=>AffineMap.lineMap x y s)
      simp only [AffineMap.lineMap_apply_module']
      fun_prop
    have u:0∈Icc ((h ∘ L) 0) ((h ∘ L) 1):=by simpa only [Set.mem_Icc,Function.comp_apply,L,AffineMap.lineMap_apply_zero,AffineMap.lineMap_apply_one] using And.intro le ge
    obtain ⟨s,sa,at0⟩:=intermediate_value_Icc (show (0:ℝ)≤1 by norm_num) (hc.comp cont.continuousOn maps) u
    have vs:=maps sa
    have eq:=glue (L s) vs at0
    have together:dist x (L s)+dist (L s) y=dist x y:=by
      change dist x (AffineMap.lineMap x y s)+dist (AffineMap.lineMap x y s) y=dist x y
      simp only [dist_left_lineMap,dist_lineMap_right,Real.norm_eq_abs,abs_of_nonneg sa.1,abs_of_nonneg (sub_nonneg.mpr sa.2)]
      ring
    calc
      dist (A x) (B y) ≤ dist (A x) (A (L s))+dist (A (L s)) (B y) := dist_triangle _ _ _
      _ = dist (A x) (A (L s))+dist (B (L s)) (B y) := by rw [eq]
      _ ≤ K*dist x (L s)+K*dist (L s) y := add_le_add (la.dist_le_mul x hx (L s) vs) (lb.dist_le_mul (L s) vs y hy)
      _ = K*dist x y := by rw [←mul_add,together]
  refine lipschitzOnWith_iff_dist_le_mul.mpr ?_
  intro x hx y hy
  by_cases a:h x≤0 <;> by_cases b:h y≤0
  · simpa [a,b] using la.dist_le_mul x hx y hy
  · simpa [a,b] using cross x hx y hy a (le_of_not_ge b)
  · have rev:=cross y hy x hx b (le_of_not_ge a)
    rw [dist_comm (A y) (B x),dist_comm y x] at rev
    simpa [a,b] using rev
  · simpa [a,b] using lb.dist_le_mul x hx y hy
end
end EMClassification
#print axioms EMClassification.two_original_edge_branches_on_a_convex_angular_chart_glue_across_the_shared_true_switch_without_a_loss_in_their_larger_lipschitz_constant
