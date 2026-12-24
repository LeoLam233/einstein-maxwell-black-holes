import TOD4_TOD5_S1_ACTUAL_TWO_STRUCTURED_LOCAL_WEAK_ROOMS_GLUE_IN_THE_REAL_OPEN_BASE_SPAN_AT_THE_SAME_ORIGINAL_ANCHOR_R2
import TOD4_TOD5_S1_ACTUAL_COMPACT_WEAK_GRAPH_OVER_AN_OPEN_BASE_SPAN_RETAINS_THE_ORIGINAL_QUOTIENT_WITHOUT_ASSIGNING_VALUES_OUTSIDE_THE_SPAN_R2
import TOD4_TOD5_S1_ACTUAL_THE_ORIGINAL_CLOSED_LABEL_EMBEDDING_RESTRICTS_TO_THE_REAL_SHORT_SOURCE_WITH_THE_SAME_CANONICAL_SUPPORT_R2
import TOD4_TOD5_S1_ACTUAL_THE_COMPACT_OLD_CUT_EMBEDDING_KEEPS_EVERY_OVERLAP_ANCHOR_IN_ITS_REAL_LOCAL_TIME_INTERVAL
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_SHORT_FLOW_CLASS_AND_ITS_CLOCK_RECOVER_THE_SAME_RETAINED_OLD_ANCHOR_IN_EVERY_RECEIVING_RECTANGLE

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology
noncomputable section

set_option maxHeartbeats 4200000 in
/-- Shrink the actual weak rooms by the continuous old clocks, then
choose a finite closed working cover. Each overlap of two such rooms
uses one and the same retained old label, so its closed contact germs
agree. This glues the actual compact weak graph in the real short
source, preserves the original label embedding and obtains physical
inverse charts on the whole graph. No pairwise overlap premise or
extension of the quotient outside its open span is required. -/
theorem actualS1_true_old_clock_buffers_construct_one_compact_labelled_gamma_and_retain_its_exact_local_room_germs
    {L X Y M : Type*} [TopologicalSpace L] [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] [TopologicalSpace M]
    (K A₀ : Set L) (f : K→X) (FE : IsClosedEmbedding f) (AC : IsClosed A₀)
    (U : Set X) (φ : ℝ×X→X) (r : ℝ) (T : ActualS1ShortLocalFlowData U φ r)
    (τ : X→ℝ) (clk : ∀ x∈U,∀ t∈Icc (-r) r,τ (φ (t,x))=τ x+t)
    (e : Y→Quotient (actualS1ShortLocalFlowSetoid U φ r T)) (eI : Injective e)
    (C D : Set Y) (CC : IsCompact C) (CD : C⊆closure D)
    (old : C→ℝ) (oldC : Continuous old) (P F E : Set X) (PF : Disjoint P F)
    (u : C→U) (up : ∀ j,e j.val=Quotient.mk (actualS1ShortLocalFlowSetoid U φ r T) (u j))
    (uτ : ∀ j,old j=τ (u j).val)
    (G : C→ActualS1ShortClosedWeakRoom U φ r T τ e D P F E)
    (oldO : ∀ j : C,j.val∈(G j).O) (oldJ : ∀ j : C,old j∈(G j).J)
    (anchor : ∀ j k : C,k.val∈(G j).O→ old k∈(G j).J→(G j).h k.val=old k)
    (positive : ∀ j q,q∈D∩(G j).O→((G j).γ q).val∈f '' (Subtype.val ⁻¹' A₀))
    (π : X→M) (v : L→M) (back : ∀ z : K,π (f z)=v z.val)
    (native : ∀ j q,q∈closure D∩(G j).O→
      ∃ d : OpenPartialHomeomorph X M,((G j).γ q).val∈d.source∧EqOn π d d.source) :
    let p : U→Quotient (actualS1ShortLocalFlowSetoid U φ r T) := Quotient.mk _
    ∃ W : Set Y,IsCompact W∧C⊆interior W∧
      let V := W∩closure D
      ∃ (CV : C⊆V) (Γ : V→U),IsClosedEmbedding Γ∧IsCompact (range Γ)∧
        (∀ q,p (Γ q)=e q.val)∧(∀ j : C,Γ ⟨j.val,CV j.property⟩=u j)∧
        (∀ q : V,∃ (j : C) (N : Set Y),IsOpen N∧q.val∈N∧N⊆(G j).O∧
          ∀ y : V,y.val∈N→Γ y=(G j).γ y.val)∧
        ∃ (K' : Set L) (J : K'→K) (i : K'→U),
          K'⊆A₀∧IsCompact K'∧IsClosedEmbedding i∧range i=range Γ∧
          (∀ z : K',(J z).val=z.val)∧(∀ z : K',(i z).val=f (J z)) ∧
          (∀ z : K',π (i z).val=v z.val)∧
          ∀ z : K',∃ d : OpenPartialHomeomorph X M,(i z).val∈d.source∧EqOn π d d.source := by
  classical
  intro p
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp CC
  have EC : IsClosedEmbedding (Subtype.val : C→Y) :=
    continuous_subtype_val.isClosedEmbedding Subtype.val_injective
  have shrink (j : C) : ∃ B : Set Y,IsCompact B∧j.val∈interior B∧B⊆(G j).O∧
      ∀ k : C,k.val∈B→ old k∈(G j).J :=
    actualS1_finite_native_transverse_buffers_keep_all_nearby_original_cut_representative_clocks_inside_their_own_true_interval
      Subtype.val EC old oldC j (G j).O (G j).Oo (oldO j) (G j).J (G j).Jo (oldJ j)
  choose B Bc Bi BO BJ using shrink
  obtain ⟨J,JC⟩ := CC.elim_finite_subcover (fun j=>interior (B j)) (fun _=>isOpen_interior)
    (fun q Q=>mem_iUnion.mpr ⟨⟨q,Q⟩,Bi ⟨q,Q⟩⟩)
  let I := {j : C // j∈J}
  let Wj (j : I) := B j.val
  let γ (j : I) := (G j.val).γ
  have cover : C⊆⋃ j,interior (Wj j) := by
    intro q Q
    obtain ⟨j,J'⟩ := mem_iUnion.mp (JC Q)
    obtain ⟨H,h⟩ := mem_iUnion.mp J'
    exact mem_iUnion.mpr ⟨⟨j,H⟩,h⟩
  have agree (i j : I) (q : Y) (Q : q∈C) (Qi : q∈Wj i) (Qj : q∈Wj j) :
      ∀ᶠ y in 𝓝 q,y∈closure D→γ i y=γ j y := by
    let k : C := ⟨q,Q⟩
    have I₀ : q∈(G i.val).O := BO i.val Qi
    have J₀ : q∈(G j.val).O := BO j.val Qj
    have Ii : old k∈(G i.val).J := BJ i.val k Qi
    have Jj : old k∈(G j.val).J := BJ j.val k Qj
    exact actualS1_two_structured_true_weak_rooms_agree_on_their_whole_closed_germ_at_the_same_original_old_anchor
      U φ r T τ clk e D P F E PF (G i.val) (G j.val) q (CD Q) ⟨I₀,J₀⟩ (old k)
      (anchor i.val k I₀ Ii) (anchor j.val k J₀ Jj) ⟨Ii,Jj⟩
  obtain ⟨K₁,j,f₁,_,Jid,Fread,f₁E,support⟩ :=
    actualS1_original_closed_label_embedding_restricts_to_the_genuine_short_source_with_the_same_original_support K f FE U
  have pos (i : I) : MapsTo (γ i) (D∩interior (Wj i)) (f₁ '' (Subtype.val ⁻¹' A₀)) := by
    rw [support]
    exact fun q Q=>positive i.val q ⟨Q.1,BO i.val (interior_subset Q.2)⟩
  obtain ⟨W,WC,WI,WB,CV,Γ,ΓE,ΓC,pΓ,Γγ,K',j',i,KA,KI,iE,IR,j'I,ieq⟩ :=
    actualS1_finite_weak_graph_over_a_real_base_span_retains_the_original_label_embedding_and_the_actual_quotient_map
      K₁ A₀ f₁ f₁E AC C D CC CD Wj (fun j=>(Bc j.val).isClosed) cover p e eI γ
      (fun j=>(G j.val).γC.mono (fun _ Q=>⟨Q.1,BO j.val (interior_subset Q.2)⟩))
      (fun j q Q J=>((G j.val).contact q ⟨Q,BO j.val (interior_subset J)⟩).2)
      agree pos
  have same (z : K') : (i z).val=f (j (j' z)) := by rw [ieq]; exact Fread (j' z)
  have kept (k : C) : Γ ⟨k.val,CV k.property⟩=u k := by
    let q : (W∩closure D : Set Y) := ⟨k.val,CV k.property⟩
    obtain ⟨j,J⟩ := mem_iUnion.mp (WB q.property.1)
    have Qj : k.val∈(G j.val).O := BO j.val (interior_subset J)
    have oldj : old k∈(G j.val).J := BJ j.val k (interior_subset J)
    have hk := anchor j.val k Qj oldj
    have mov := (G j.val).motion k.val Qj ((G j.val).h k.val) (hk.symm ▸ oldj)
    have con := (G j.val).contact k.val ⟨CD k.property,Qj⟩
    have clock : τ ((G j.val).γ k.val).val=τ (u k).val := by
      rw [con.1,mov.2.1,hk,uτ]
    change Γ q=u k
    rw [Γγ j q J]
    exact actualS1_true_short_class_and_clock_separate_the_labelled_source U φ r T τ clk
      (Prod.ext (con.2.trans (up k)) clock)
  have germs (q : (W∩closure D : Set Y)) :
      ∃ (j : C) (N : Set Y),IsOpen N∧q.val∈N∧N⊆(G j).O∧
        ∀ y : (W∩closure D : Set Y),y.val∈N→Γ y=(G j).γ y.val := by
    obtain ⟨j,J⟩ := mem_iUnion.mp (WB q.property.1)
    exact ⟨j.val,interior (Wj j),isOpen_interior,J,
      fun y Yy=>BO j.val (interior_subset Yy),fun y Yy=>Γγ j y Yy⟩
  refine ⟨W,WC,WI,CV,Γ,ΓE,ΓC,pΓ,kept,germs,K',j∘j',i,KA,KI,iE,IR,?_,same,?_,?_⟩
  · intro z
    change (j (j' z)).val=z.val
    rw [Jid,j'I]
  · intro z
    rw [same,back,Jid,j'I]
  · intro z
    have Z : i z∈range Γ := IR ▸ mem_range_self z
    obtain ⟨q,hr⟩ := Z
    obtain ⟨j,J⟩ := mem_iUnion.mp (WB q.property.1)
    rw [←hr,Γγ j q J]
    exact native j.val q.val ⟨q.property.2,BO j.val (interior_subset J)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_old_clock_buffers_construct_one_compact_labelled_gamma_and_retain_its_exact_local_room_germs
