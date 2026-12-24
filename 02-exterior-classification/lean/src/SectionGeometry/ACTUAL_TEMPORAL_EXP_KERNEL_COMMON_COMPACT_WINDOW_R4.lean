import TOD4_S1_ACTUAL_TEMPORAL_EXP_KERNEL_TRUE_CHANGE_OF_VARIABLES_R5

open Set Filter Function Metric
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- Produce a common fixed compact target for the same actual
auxiliary exponential and all sufficiently small tangent support,
while the pulled-back coordinates remain in the genuine joint chart. -/
theorem actualS1_original_exp_kernel_has_common_compact_window
    (e : OpenPartialHomeomorph GeodesicState GeodesicState)
    (Exp : GeodesicState→SpaceTimeModel) (E : ∀ z,e z=(z.1,Exp z))
    (q : SpaceTimeModel) (Q : (q,0)∈e.source) (centre : e (q,0)=(q,q))
    (O : Set GeodesicState) (Oo : IsOpen O) (qO : (q,q)∈O) :
    ∃ (U V K : Set SpaceTimeModel) (ε : ℝ),IsOpen U ∧ q∈U ∧ IsOpen V ∧
      IsCompact K ∧ K⊆V ∧ U×ˢV⊆O ∧ 0<ε ∧
      ∀ x∈U,∀ v : SpaceTimeModel,‖v‖≤ε→v∈actualS1ExpKernelBack e x '' K := by
  obtain ⟨r,r0,RO⟩ := Metric.mem_nhds_iff.mp (Oo.mem_nhds qO)
  let V := ball q r
  let K := closedBall q (r/2)
  have Qe : ContinuousAt e (q,0) := e.continuousOn.continuousAt (e.open_source.mem_nhds Q)
  have Qn : (Prod.snd ∘ e) ⁻¹' ball q (r/2)∈𝓝 ((q,0):GeodesicState) := by
    have C : ContinuousAt (Prod.snd∘e) (q,0) := continuous_snd.continuousAt.comp Qe
    apply C
    rw [Function.comp_apply,centre]
    exact ball_mem_nhds q (half_pos r0)
  obtain ⟨s,s0,S⟩ := Metric.mem_nhds_iff.mp (inter_mem Qn (e.open_source.mem_nhds Q))
  let δ := min (r/2) (s/2)
  have δ0 : 0<δ := lt_min (half_pos r0) (half_pos s0)
  let U := ball q δ
  have toV : U⊆V := ball_subset_ball ((min_le_left _ _).trans (half_lt_self r0).le)
  have OV : U×ˢV⊆O := by
    intro z Z
    apply RO
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨mem_ball.mp (toV Z.1),mem_ball.mp Z.2⟩
  refine ⟨U,V,K,δ,isOpen_ball,mem_ball_self δ0,isOpen_ball,isCompact_closedBall _ _,
    (closedBall_subset_ball (half_lt_self r0)),OV,δ0,?_⟩
  intro x X v V'
  have P : (x,v)∈ball ((q,0):GeodesicState) s := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right]
    exact ⟨((mem_ball.mp X).trans_le (min_le_right _ _)).trans (half_lt_self s0),
      (V'.trans (min_le_right _ _)).trans_lt (half_lt_self s0)⟩
  obtain ⟨b,Q'⟩ := S P
  have Y : Exp (x,v)∈K := by
    change (e (x,v)).2∈ball q (r/2) at b
    rw [E] at b
    exact ball_subset_closedBall b
  have read : actualS1ExpKernelBack e x (Exp (x,v))=v := by
    have H := e.left_inv Q'
    rw [E] at H
    have HV := congrArg (fun z : GeodesicState=>z.2) H
    exact HV
  exact ⟨Exp (x,v),Y,read⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_original_exp_kernel_has_common_compact_window
