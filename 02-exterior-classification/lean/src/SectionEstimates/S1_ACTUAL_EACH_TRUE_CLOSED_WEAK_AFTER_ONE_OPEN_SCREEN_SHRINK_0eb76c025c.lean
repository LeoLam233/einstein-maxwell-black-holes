import TOD4_TOD5_S1_ACTUAL_THE_NATIVE_WEAK_HEIGHT_GERM_REPRESENTS_THE_SAME_CLOSED_VISIBLE_QUOTIENT_CLASS_R3
import TOD4_TOD5_S1_ACTUAL_THE_COMPACT_OLD_CUT_EMBEDDING_KEEPS_EVERY_OVERLAP_ANCHOR_IN_ITS_REAL_LOCAL_TIME_INTERVAL

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology
noncomputable section

set_option maxHeartbeats 1800000 in
/-- After constructing the true short source and its fixed-clock
transverse chart, shrink only the open transverse neighborhood.
Continuity at a retained old label pays both the original short
source membership of every nearby closed-visible contact and one
common strict time buffer, including at the natural collapsed edge. -/
theorem actualS1_true_local_weak_height_selects_its_own_open_transverse_contact_buffer
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : OpenPartialHomeomorph (ℝ×Y) X) (U : Set X) (Uo : IsOpen U)
    (B C : Set Y) (Bo : IsOpen B) (z : Y) (zB : z∈B) (zC : z∈C)
    (a r : ℝ) (r₀ : 0<r) (s : Y→ℝ) (sC : ContinuousOn s C) (sa : s z=a)
    (src : (a,z)∈F.source) (old : F (a,z)∈U) :
    ∃ W : Set Y,IsOpen W∧z∈W∧W⊆B∧
      ∀ y∈W, y∈C→s y∈Ioo (a-r) (a+r)∧(s y,y)∈F.source∧F (s y,y)∈U := by
  have src' : (s z,z)∈F.source := by rwa [sa]
  have old' : F (s z,z)∈U := by rwa [sa]
  have time : s z∈Ioo (a-r) (a+r) := by
    rw [sa]
    exact ⟨by linarith,by linarith⟩
  have h : ContinuousWithinAt (fun y=> (s y,y)) C z :=
    (sC z zC).prodMk continuousWithinAt_id
  have E₁ : ∀ᶠ y in 𝓝[C] z,s y∈Ioo (a-r) (a+r) :=
    (sC z zC).tendsto.eventually (isOpen_Ioo.mem_nhds time)
  have E₂ : ∀ᶠ y in 𝓝[C] z,(s y,y)∈F.source :=
    h.tendsto.eventually (F.open_source.mem_nhds src')
  have fc := F.continuousOn.continuousAt (F.open_source.mem_nhds src')
  have E₃ : ∀ᶠ y in 𝓝[C] z,F (s y,y)∈U :=
    (fc.tendsto.comp h.tendsto).eventually (Uo.mem_nhds old')
  have all : ∀ᶠ y in 𝓝 z,y∈C→
      s y∈Ioo (a-r) (a+r)∧(s y,y)∈F.source∧F (s y,y)∈U := by
    rw [←eventually_nhdsWithin_iff]
    exact E₁.and (E₂.and E₃)
  obtain ⟨O,OP,Oo,zO⟩ := mem_nhds_iff.mp all
  exact ⟨B∩O,Bo.inter Oo,⟨zB,zO⟩,inter_subset_left,fun _ Y=>OP Y.2⟩

set_option maxHeartbeats 1600000 in
/-- Picking compact boxes after the true contact buffer is known
keeps nearby retained old labels and *all* nearby visible graph
contacts in the actual working rooms, also on closed overlaps. -/
theorem actualS1_true_contact_buffers_and_canonical_old_cut_embedding_pay_one_compact_working_screen
    {X Y C : Type*} [TopologicalSpace X] [TopologicalSpace Y] [LocallyCompactSpace Y]
    [TopologicalSpace C] (p : C→Y) (PE : IsClosedEmbedding p)
    (τ : C→ℝ) (τC : Continuous τ) (c : C)
    (F : OpenPartialHomeomorph (ℝ×Y) X) (U : Set X) (Uo : IsOpen U)
    (B W : Set Y) (Bo : IsOpen B) (cB : p c∈B) (cW : p c∈W)
    (r : ℝ) (r₀ : 0<r) (s : Y→ℝ) (sC : ContinuousOn s W) (sa : s (p c)=τ c)
    (src : (τ c,p c)∈F.source) (old : F (τ c,p c)∈U) :
    ∃ K : Set Y,IsCompact K∧p c∈interior K∧K⊆B∧
      (∀ k : C,p k∈K→τ k∈Ioo (τ c-r) (τ c+r)) ∧
      ∀ y∈K,y∈W→s y∈Ioo (τ c-r) (τ c+r)∧(s y,y)∈F.source∧F (s y,y)∈U := by
  obtain ⟨V,Vo,cV,VB,working⟩ := actualS1_true_local_weak_height_selects_its_own_open_transverse_contact_buffer
    F U Uo B W Bo (p c) cB cW (τ c) r r₀ s sC sa src old
  obtain ⟨K,KC,Ki,KV,anchors⟩ :=
    actualS1_finite_native_transverse_buffers_keep_all_nearby_original_cut_representative_clocks_inside_their_own_true_interval
      p PE τ τC c V Vo cV (Ioo (τ c-r) (τ c+r)) isOpen_Ioo ⟨by linarith,by linarith⟩
  exact ⟨K,KC,Ki,KV.trans VB,anchors,fun y Y=>working y (KV Y)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_local_weak_height_selects_its_own_open_transverse_contact_buffer
#print axioms EMClassification.Tod4.actualS1_true_contact_buffers_and_canonical_old_cut_embedding_pay_one_compact_working_screen
