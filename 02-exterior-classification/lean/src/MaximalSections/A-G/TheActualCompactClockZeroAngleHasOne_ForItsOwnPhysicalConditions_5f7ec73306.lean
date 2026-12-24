import C30RTod5TheSameActualMixedGramApproachesItsExactRindlerCapMatrixUniformlyOnEveryCompactSubroomR2

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Topology
noncomputable section
set_option autoImplicit false

private theorem true_received_subroom_with_compact_buffer
    {C:Type*}[TopologicalSpace C](e:OpenPartialHomeomorph C (ℝ×ℝ))(x:C)(hx:x∈e.source):
    ∃U K:Set C,IsOpen U ∧ x∈U ∧ U⊆K ∧ IsCompact K ∧ K⊆e.source:=by
  obtain ⟨δ,dp,dt⟩:=Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hx)
  let a:=δ/2
  have ap:0<a:=half_pos dp
  have atg:closedBall (e x) a⊆e.target:=(closedBall_subset_ball (half_lt_self dp)).trans dt
  let K:=e.symm '' closedBall (e x) a
  let U:=e.source ∩ e ⁻¹' ball (e x) a
  have kc:IsCompact K:= (isCompact_closedBall (e x) a).image_of_continuousOn (e.continuousOn_symm.mono atg)
  refine ⟨U,K,e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball,
    ⟨hx,mem_ball_self ap⟩,?_,kc,?_⟩
  · intro y hy
    exact ⟨e y,ball_subset_closedBall hy.2,e.left_inv hy.1⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact e.map_target (atg hz)

/-- The physical normalized errors can be certified only on compact
subrooms of genuine receiving charts. Shrink on the same chart before
choosing a finite cover; then take a single strictly positive width.
No chart is extended beyond its actual angle source. -/
theorem c30rTod5_the_actual_angle_cover_uses_one_positive_width_and_only_compact_receiving_subrooms
    {C:Type*}[TopologicalSpace C][CompactSpace C]
    (θ:C→OpenPartialHomeomorph C (ℝ×ℝ))(self:∀j,j∈(θ j).source)
    (test:C→C→ℝ→Prop)
    (localPrice:∀j(K:Set C),IsCompact K→K⊆(θ j).source→
      ∃d>0,∀y∈K,∀r∈Ioo (0:ℝ) d,test j y r):
    ∃ (F:Finset C)(K:C→Set C)(d:ℝ),0<d ∧
      (∀j∈F,IsCompact (K j) ∧ K j⊆(θ j).source) ∧
      (∀y,∃j∈F,y∈K j) ∧
      ∀j∈F,∀y∈K j,∀r∈Ioo (0:ℝ) d,test j y r:=by
  classical
  choose U K Uo Ux UK kc sub using fun j=>true_received_subroom_with_compact_buffer (θ j) j (self j)
  obtain ⟨F,cov⟩:=isCompact_univ.elim_finite_subcover U Uo
    (fun x _=>mem_iUnion.mpr ⟨x,Ux x⟩)
  choose w wp paid using fun j=>localPrice j (K j) (kc j) (sub j)
  have lower(s:Finset C):∃d>0,∀j∈s,d≤w j:=by
    induction s using Finset.induction_on with
    | empty=>exact ⟨1,zero_lt_one,by simp⟩
    | @insert j s h hs=>
      obtain ⟨δ,dp,low⟩:=hs
      refine ⟨min δ (w j),lt_min dp (wp j),?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (low i hi)
  obtain ⟨d,dp,low⟩:=lower F
  refine ⟨F,K,d,dp,fun j _=>⟨kc j,sub j⟩,?_,?_⟩
  · intro y
    obtain ⟨j,hj,hy⟩:=mem_iUnion₂.mp (cov (mem_univ y))
    exact ⟨j,hj,UK j hy⟩
  · intro j hj y hy r hr
    exact paid j y hy r ⟨hr.1,hr.2.trans_le (low j hj)⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_angle_cover_uses_one_positive_width_and_only_compact_receiving_subrooms
