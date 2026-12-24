import TOD4_TOD5_S1_ACTUAL_EVERY_RETAINED_ORIGINAL_LABEL_PAYS_ITS_OWN_COPIED_EXTERIOR_CLOSURE_AND_CLOSED_VISIBLE_TIME_FIBRE_R2

/-! Choose the short-flow length only after taking a finite cover by genuine
*exact* larger rectangles. Recenter at the time of any retained old point:
the new interval stays strictly within one of these actual exact rooms and
its new anchor lies between that room's own two (possibly capped) heights. -/
namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology
noncomputable section

structure ActualS1LargeExactClockRectangle
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (D : Set X) (τ : X → ℝ) where
  F : OpenPartialHomeomorph (ℝ×Y) X
  a : ℝ
  d : ℝ
  d0 : 0 < d
  V : Set Y
  Vo : IsOpen V
  src : Ioo (a-2*d) (a+2*d) ×ˢ V ⊆ F.source
  clk : ∀ q ∈ F.source, τ (F q) = q.1
  lo : Y → ℝ
  hi : Y → ℝ
  lc : ContinuousOn lo V
  hc : ContinuousOn hi V
  rectangle : ∀ t ∈ Ioo (a-2*d) (a+2*d), ∀ y ∈ V, F (t,y) ∈ D ↔ lo y < t ∧ t < hi y

set_option maxHeartbeats 2500000 in
theorem actualS1_finitely_many_large_exact_clock_rectangles_allow_one_short_radius_and_a_same_root_anchor_at_every_original_old_point
    {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] (D K : Set X)
    (KC : IsCompact K) (KD : K ⊆ closure D) (τ : X → ℝ)
    (C : ι → ActualS1LargeExactClockRectangle (Y:=Y) D τ)
    (cov : K ⊆ ⋃ i, (C i).F '' (Ioo ((C i).a-(C i).d) ((C i).a+(C i).d) ×ˢ (C i).V)) :
    ∃ δ > 0, ∀ x ∈ K, ∃ (i : ι) (y : Y),
      let R := C i
      y ∈ R.V ∧ R.F (τ x,y) = x ∧ τ x ∈ Icc (R.lo y) (R.hi y) ∧
      Icc (τ x-δ) (τ x+δ) ⊆ Ioo (R.a-2*R.d) (R.a+2*R.d) ∧
      ∀ t ∈ Icc (τ x-δ) (τ x+δ), ∀ z ∈ R.V,
        (t,z) ∈ R.F.source ∧ (R.F (t,z) ∈ D ↔ R.lo z < t ∧ t < R.hi z) := by
  classical
  let U (i : ι) := (C i).F '' (Ioo ((C i).a-(C i).d) ((C i).a+(C i).d) ×ˢ (C i).V)
  have inside (i : ι) :
      Ioo ((C i).a-(C i).d) ((C i).a+(C i).d) ×ˢ (C i).V ⊆
        Ioo ((C i).a-2*(C i).d) ((C i).a+2*(C i).d) ×ˢ (C i).V := by
    rintro q ⟨Q,Y⟩
    exact ⟨⟨by linarith only [Q.1,(C i).d0],by linarith only [Q.2,(C i).d0]⟩,Y⟩
  have Uo (i : ι) : IsOpen (U i) :=
    (C i).F.isOpen_image_of_subset_source (isOpen_Ioo.prod (C i).Vo) ((inside i).trans (C i).src)
  obtain ⟨N,cover⟩ := KC.elim_finite_subcover U Uo cov
  have mins (J : Finset ι) : ∃ δ > 0, ∀ i ∈ J, δ ≤ (C i).d := by
    induction J using Finset.induction_on with
    | empty =>
      exact ⟨1,zero_lt_one,by simp⟩
    | @insert j J _ ih =>
      obtain ⟨d,d0,hd⟩ := ih
      refine ⟨min (C j).d d,lt_min (C j).d0 d0,?_⟩
      intro i I
      rcases Finset.mem_insert.mp I with rfl|I
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hd i I)
  obtain ⟨δ,δ0,n⟩ := mins N
  refine ⟨δ,δ0,?_⟩
  intro x X
  obtain ⟨i,Q⟩ := mem_iUnion.mp (cover X)
  obtain ⟨I,⟨q,W,F⟩⟩ := mem_iUnion.mp Q
  let R := C i
  have B : q∈Ioo (R.a-2*R.d) (R.a+2*R.d) ×ˢ R.V := inside i W
  have wx : τ x=q.1 := F ▸ R.clk q (R.src B)
  have fx : R.F (τ x,q.2)=x := by rw [wx]; exact F
  have rB : Icc (τ x-δ) (τ x+δ) ⊆ Ioo (R.a-2*R.d) (R.a+2*R.d) := by
    intro t T
    exact ⟨by linarith only [wx,W.1.1,T.1,n i I],
      by linarith only [wx,W.1.2,T.2,n i I]⟩
  have qa : τ x∈Ioo (R.a-2*R.d) (R.a+2*R.d) := wx.symm ▸ B.1
  have qC : R.F (τ x,q.2) ∈ closure D := fx.symm ▸ KD X
  have read := actualS1_same_selected_exterior_closure_in_a_true_temporal_product_reads_its_closed_visible_interval
    R.F D _ R.V isOpen_Ioo R.Vo R.src R.lo R.hi R.lc R.hc R.rectangle
    (τ x) q.2 qa B.2 qC
  exact ⟨i,q.2,B.2,fx,read,rB,fun t T z Z => ⟨R.src ⟨rB T,Z⟩,R.rectangle t (rB T) z Z⟩⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_finitely_many_large_exact_clock_rectangles_allow_one_short_radius_and_a_same_root_anchor_at_every_original_old_point
