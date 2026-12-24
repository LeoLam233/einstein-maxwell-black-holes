import TOD6_HORIZON_ACTUAL_UNIT_NULL_JOINT_SHORT_FLOW_R3

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-! Joint small-time flow for the actual normalized auxiliary
vertical, in a selected genuine written box. This applies
away from the timelike stationary region. -/
theorem actualS1_written_temporal_observer_joint_short_flow
    (F : SpaceTimeModel→SpaceTimeModel) (q : SpaceTimeModel) (hf : ContDiffAt ℝ 1 F q)
    (V : Set SpaceTimeModel) (hV : V∈𝓝 q) :
    ∃ ρ > 0, ∃ τ > 0, ∃ f : SpaceTimeModel × ℝ → SpaceTimeModel,
      ContinuousOn f (ball q ρ ×ˢ Ioo (-τ) τ) ∧
      ∀ x ∈ ball q ρ, f (x,0)=x ∧
        ∀ t ∈ Ioo (-τ) τ,f (x,t)∈V ∧
          HasDerivAt (fun s=>f (x,s)) (F (f (x,t))) t := by
  obtain ⟨ε,hε,R,r,_,_,hr,hPL⟩ := IsPicardLindelof.of_contDiffAt_one hf
  obtain ⟨f,hF,hCont⟩ := (hPL 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hqB : q ∈ closedBall q r := mem_closedBall_self hr.le
  have hF0 : f (q,0) = q := (hF q hqB).1
  have hProd : closedBall q r ×ˢ Icc ((0:ℝ)-ε) ((0:ℝ)+ε) ∈ 𝓝 (q,0) := by
    exact prod_mem_nhds (closedBall_mem_nhds _ hr) (Icc_mem_nhds (by linarith) (by linarith))
  have hf₀ := hCont.continuousAt hProd
  have hMem : ∀ᶠ v in 𝓝 (q,0), f v ∈ V := hf₀.eventually (hF0.symm ▸ hV)
  obtain ⟨δ,hδ,hSmall⟩ := Metric.mem_nhds_iff.mp hMem
  let ρ := min δ r
  let τ := min δ ε
  have hρ : 0 < ρ := lt_min hδ hr
  have hτ : 0 < τ := lt_min hδ hε
  have hBox : ball q ρ ×ˢ Ioo (-τ) τ ⊆ closedBall q r ×ˢ Icc ((0:ℝ)-ε) (0+ε) := by
    intro v hv
    exact ⟨ball_subset_closedBall ((ball_subset_ball (min_le_right _ _)) hv.1),
      ⟨by simpa only [zero_sub] using (neg_le_neg (min_le_right δ ε)).trans hv.2.1.le,
        by simpa only [zero_add] using hv.2.2.le.trans (min_le_right δ ε)⟩⟩
  refine ⟨ρ,hρ,τ,hτ,f,hCont.mono hBox,?_⟩
  intro x hx
  have hx' : x ∈ closedBall q r := ball_subset_closedBall ((ball_subset_ball (min_le_right _ _)) hx)
  refine ⟨(hF x hx').1,?_⟩
  intro t ht
  have ht' : t ∈ Ioo ((0:ℝ)-ε) (0+ε) := by
    simpa only [zero_sub,zero_add] using
      (show t ∈ Ioo (-ε) ε from ⟨(neg_le_neg (min_le_right δ ε)).trans_lt ht.1,
        ht.2.trans_le (min_le_right δ ε)⟩)
  refine ⟨hSmall ?_,((hF x hx').2 t (Ioo_subset_Icc_self ht')).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)⟩
  rw [mem_ball,Prod.dist_eq,max_lt_iff]
  refine ⟨(mem_ball.mp hx).trans_le (min_le_left _ _),?_⟩
  rw [Real.dist_eq,sub_zero,abs_lt]
  exact ⟨(neg_le_neg (min_le_left δ ε)).trans_lt ht.1,ht.2.trans_le (min_le_left δ ε)⟩


end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_written_temporal_observer_joint_short_flow