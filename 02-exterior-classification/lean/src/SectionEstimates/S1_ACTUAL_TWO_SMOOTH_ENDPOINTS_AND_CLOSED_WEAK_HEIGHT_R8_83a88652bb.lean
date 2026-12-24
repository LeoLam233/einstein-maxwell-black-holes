import TOD4_TOD5_S1_ACTUAL_THE_REAL_NONCRITICAL_GAP_COMPLETES_THE_SAME_WEAK_LIPSCHITZ_PRICE_IN_ITS_UNFLATTENED_SCREEN_R4
import TOD4_TOD5_S1_ACTUAL_THE_CANONICAL_WEAK_CUT_HEIGHT_IS_LOCALLY_LIPSCHITZ_ON_EVERY_TRUE_POSITIVE_GAP_SCREEN_R2

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 6400000 in
/-- The two smooth real endpoint heights pay their own local
Lipschitz prices regardless of any inactive artificial time
cap. Only the true interior weak graph uses the physical
spacelike slope estimate. Their common price extends across
the actual natural collapsed edge in the original chart, ready
for a.e. conormals and the same native inward smoothing. -/
theorem actualS1_same_true_endpoint_and_interior_prices_give_lipschitz_on_the_closed_visible_height_near_every_real_contact
    (O : Set SpaceModel) (Oo : IsOpen O) (lo hi u : SpaceModel→ℝ) (p : SpaceModel) (P : p∈O)
    (lS : ContDiffOn ℝ ∞ lo O) (hS : ContDiffOn ℝ ∞ hi O)
    (visibility : 0≤(hi-lo) p) (regular : (hi-lo) p=0→fderiv ℝ (hi-lo) p≠0)
    (uC : ContinuousOn u (O∩{x|lo x≤hi x}))
    (bounds : ∀ x∈O,lo x<hi x→lo x≤u x∧u x≤hi x)
    (L : NNReal)
    (old : ∀ x∈O,lo x<u x→u x<hi x→DifferentiableAt ℝ u x∧‖fderiv ℝ u x‖≤(L:ℝ)) :
    ∃ r>0,ball p r⊆O∧∃ K : NNReal,LipschitzOnWith K u (ball p r∩{x|lo x≤hi x}) := by
  let h := hi-lo
  have HS := (hS.sub lS).contDiffAt (Oo.mem_nhds P)
  obtain ⟨A,V,VN,loL⟩ := ((lS.contDiffAt (Oo.mem_nhds P)).of_le (by simp : (1:WithTop ENat)≤∞)).exists_lipschitzOnWith
  obtain ⟨B,W,WN,hiL⟩ := ((hS.contDiffAt (Oo.mem_nhds P)).of_le (by simp : (1:WithTop ENat)≤∞)).exists_lipschitzOnWith
  have center : O∩V∩W∈𝓝 p := inter_mem (inter_mem (Oo.mem_nhds P) VN) WN
  obtain ⟨r,r₀,inc⟩ := Metric.mem_nhds_iff.mp center
  let U := ball p r
  have UO : U⊆O := fun _ T=>(inc T).1.1
  let Q := U∩{x : SpaceModel|lo x<hi x}
  have Qo : IsOpen Q := by
    apply isOpen_iff_mem_nhds.mpr
    intro z Z
    have zU : z∈U := Z.1
    have zO := UO zU
    have hz : lo z<hi z := Z.2
    have ev := ((lS.continuousOn z zO).continuousAt (Oo.mem_nhds zO)).eventually_lt
      ((hS.continuousOn z zO).continuousAt (Oo.mem_nhds zO)) hz
    exact (isOpen_ball.eventually_mem zU).and ev
  let K := L+A+B
  have AL : (A:ℝ)≤(K:ℝ) := by
    simp only [K,NNReal.coe_add]
    linarith only [L.property,B.property]
  have BL : (B:ℝ)≤(K:ℝ) := by
    simp only [K,NNReal.coe_add]
    linarith only [L.property,A.property]
  have KL : (L:ℝ)≤(K:ℝ) := by
    simp only [K,NNReal.coe_add]
    linarith only [A.property,B.property]
  have LH : LipschitzOnWith K lo Q := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x X y Y
    exact (loL.dist_le_mul x (inc X.1).1.2 y (inc Y.1).1.2).trans
      (mul_le_mul_of_nonneg_right AL dist_nonneg)
  have HH : LipschitzOnWith K hi Q := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x X y Y
    exact (hiL.dist_le_mul x (inc X.1).2 y (inc Y.1).2).trans
      (mul_le_mul_of_nonneg_right BL dist_nonneg)
  have UC : ContinuousOn u Q := uC.mono (fun x X=>⟨UO X.1,(show lo x<hi x from X.2).le⟩)
  have LL := actualS1_same_weak_height_has_local_Lipschitz_price_on_every_open_strictly_visible_screen
    Q Qo lo hi u K LH HH UC (fun _ X=>X.2)
    (fun x X=>bounds x (UO X.1) X.2) (fun x X xl xh=>let D:=old x (UO X.1) xl xh; ⟨D.1,D.2.trans KL⟩)
  by_cases Z : h p=0
  · have C : ContinuousOn u (U∩{x|0≤h x}) := uC.mono (fun x X=>⟨UO X.1,show lo x≤hi x from sub_nonneg.mp (show 0≤hi x-lo x from X.2)⟩)
    have loc (z : SpaceModel) (Z : z∈U∩{x|0<h x}) :
        ∃ b>0,LipschitzOnWith K u ((U∩{x|0<h x})∩ball z b) := by
      obtain ⟨b,b₀,_,Lip⟩ := LL z ⟨Z.1,show lo z<hi z from sub_pos.mp (show 0<hi z-lo z from Z.2)⟩
      exact ⟨b,b₀,Lip.mono (fun _ Y=>Y.2)⟩
    obtain ⟨s,s₀,SU,K',UL⟩ :=
      actualS1_same_true_weak_lipschitz_price_reaches_the_closed_visible_patch_in_the_original_unflattened_chart
        U isOpen_ball h u p (mem_ball_self r₀) HS Z (regular Z) C K loc
    refine ⟨s,s₀,SU.trans UO,K',UL.mono ?_⟩
    intro x X
    exact ⟨X.1,show 0≤hi x-lo x from sub_nonneg.mpr X.2⟩
  · have h₀ : 0<h p := lt_of_le_of_ne visibility (Ne.symm Z)
    have pQ : p∈Q := ⟨mem_ball_self r₀,show lo p<hi p from sub_pos.mp h₀⟩
    obtain ⟨s,s₀,SQ,UL⟩ := LL p pQ
    exact ⟨s,s₀,SQ.trans (inter_subset_left.trans UO),K,UL.mono inter_subset_left⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_true_endpoint_and_interior_prices_give_lipschitz_on_the_closed_visible_height_near_every_real_contact
