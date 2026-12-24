import TOD6_OTHER_END_ACTUAL_AN_ACTUAL_FINITE_POINT_COMPACTIFICATION_WITH_THE_NATIVE_MARKED_OUTER_CAPS_RECOVERS_THE_C30R_CO_FINAL_COMPACT_CORE_OF_THE_VERY_SAME_OLD_CUT

/-! C30R hypothesis (closure): compact part plus finitely many
marked actual AF ends. An open set around the added ith cap must
contain a sufficiently late tail of that SAME old end. This file
gives the converse to the existing exact finite-cap criterion.
It does not promote the weaker old open-cover equation in
ClassificationInput to the actual cofinal-core hypothesis. -/
namespace EMClassification
open Set Function Topology
open scoped Manifold Topology ContDiff
noncomputable section
set_option autoImplicit false

section FiniteCaps
variable {X I:Type*} [TopologicalSpace X]

/-- Opens before and after adding the marked points at infinity.
The old side has exactly its original topology. -/
def c30rActualOldCutEndCapTopology
    (c:I→ℝ) (U:I→ℝ→Set X)
    (mono:∀i,Antitone (U i)) : TopologicalSpace (X⊕I) where
  IsOpen V:=IsOpen ((Sum.inl:X→X⊕I) ⁻¹' V) ∧
    ∀i,Sum.inr i∈V→∃b:ℝ,c i≤b ∧ (Sum.inl '' U i b)⊆V
  isOpen_univ:=⟨isOpen_univ,fun i _=>⟨c i,le_rfl,subset_univ _⟩⟩
  isOpen_inter:=by
    intro V W v w
    refine ⟨v.1.inter w.1,?_⟩
    intro i hi
    obtain ⟨r,rr,vr⟩:=v.2 i hi.1
    obtain ⟨s,ss,ws⟩:=w.2 i hi.2
    refine ⟨max r s,rr.trans (le_max_left _ _),?_⟩
    rintro _ ⟨x,xs,rfl⟩
    exact ⟨vr ⟨x,mono i (le_max_left _ _) xs,rfl⟩,
      ws ⟨x,mono i (le_max_right _ _) xs,rfl⟩⟩
  isOpen_sUnion:=by
    intro V W
    refine ⟨?_,?_⟩
    · have unionEq : (Sum.inl:X→X⊕I) ⁻¹' (⋃₀ V)=⋃ v:V,(Sum.inl:X→X⊕I) ⁻¹' v.val := by
        ext x
        constructor
        · intro hx
          obtain ⟨v,hv,hit⟩:=mem_sUnion.mp hx
          exact mem_iUnion.mpr ⟨⟨v,hv⟩,hit⟩
        · intro hx
          obtain ⟨v,hit⟩:=mem_iUnion.mp hx
          exact mem_sUnion.mpr ⟨v.val,v.property,hit⟩
      rw [unionEq]
      exact isOpen_iUnion (fun v:V=>(W v.val v.property).1)
    · intro i hi
      obtain ⟨v,hv,iv⟩:=mem_sUnion.mp hi
      obtain ⟨b,hb,sub⟩:=(W v hv).2 i iv
      exact ⟨b,hb,sub.trans (subset_sUnion_of_mem hv)⟩

theorem c30r_actual_old_carrier_embeds_as_the_unchanged_open_part_of_its_marked_compactification
    (c:I→ℝ) (U:I→ℝ→Set X) (mono:∀i,Antitone (U i)) :
    letI:TopologicalSpace (X⊕I):=c30rActualOldCutEndCapTopology c U mono
    IsOpenEmbedding (Sum.inl:X→X⊕I) := by
  letI:TopologicalSpace (X⊕I):=c30rActualOldCutEndCapTopology c U mono
  have cv:Continuous (Sum.inl:X→X⊕I):=⟨fun _ h=>h.1⟩
  have op:IsOpenMap (Sum.inl:X→X⊕I):=by
    intro V h
    change IsOpen ((Sum.inl:X→X⊕I) ⁻¹' (Sum.inl '' V)) ∧ _
    refine ⟨?_,?_⟩
    · rwa [Set.preimage_image_eq _ Sum.inl_injective]
    · intro i hi
      obtain ⟨x,_,r⟩:=hi
      cases r
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap cv Sum.inl_injective op

theorem c30r_actual_finite_old_end_cap_carrier_is_compact_when_all_cofinal_closed_remainders_are_compact
    [Fintype I] (c:I→ℝ) (U:I→ℝ→Set X) (mono:∀i,Antitone (U i))
    (core:∀r:I→ℝ,(∀i,c i≤r i)→IsCompact ((⋃i,U i (r i))ᶜ:Set X)) :
    letI:TopologicalSpace (X⊕I):=c30rActualOldCutEndCapTopology c U mono
    CompactSpace (X⊕I) := by
  classical
  letI:TopologicalSpace (X⊕I):=c30rActualOldCutEndCapTopology c U mono
  refine ⟨isCompact_of_finite_subcover ?_⟩
  intro K W op hw
  have cover (z:X⊕I):∃k:K,z∈W k:=mem_iUnion.mp (hw (mem_univ z))
  choose k hk using fun i:I=>cover (Sum.inr i)
  have nh (i:I):∃b:ℝ,c i≤b ∧ (Sum.inl '' U i b)⊆W (k i):=(op (k i)).2 i (hk i)
  choose b bc into using nh
  have hK:=core b bc
  let B: Set X:=((⋃i,U i (b i))ᶜ:Set X)
  have hx:IsCompact ((Sum.inl:X→X⊕I) '' B):=hK.image
    (c30r_actual_old_carrier_embeds_as_the_unchanged_open_part_of_its_marked_compactification c U mono).continuous
  obtain ⟨old,oldCover⟩:=hx.elim_finite_subcover W op (fun y _=>mem_iUnion.mpr (cover y))
  refine ⟨old ∪ Finset.univ.image k,?_⟩
  intro y _
  cases y with
  | inr i =>
    exact mem_iUnion.mpr ⟨k i,mem_iUnion.mpr ⟨Finset.mem_union.mpr (Or.inr
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)),hk i⟩⟩
  | inl x =>
    by_cases h:x∈⋃i,U i (b i)
    · obtain ⟨i,xi⟩:=mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨k i,mem_iUnion.mpr ⟨Finset.mem_union.mpr (Or.inr
        (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)),into i ⟨x,xi,rfl⟩⟩⟩
    · obtain ⟨a,ha⟩:=mem_iUnion.mp (oldCover ⟨x,h,rfl⟩)
      obtain ⟨oa,ha'⟩:=mem_iUnion.mp ha
      exact mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨Finset.mem_union.mpr (Or.inl oa),ha'⟩⟩

theorem c30r_the_late_actual_end_and_its_unique_added_point_are_one_open_cap
    (c:I→ℝ) (U:I→ℝ→Set X) (mono:∀i,Antitone (U i))
    (i:I) (b:ℝ) (cb:c i≤b) (o:IsOpen (U i b)) :
    letI:TopologicalSpace (X⊕I):=c30rActualOldCutEndCapTopology c U mono
    IsOpen (((Sum.inl:X→X⊕I) '' U i b) ∪ {Sum.inr i}) := by
  letI:TopologicalSpace (X⊕I):=c30rActualOldCutEndCapTopology c U mono
  refine ⟨?_,?_⟩
  · have e: (Sum.inl:X→X⊕I) ⁻¹' (Sum.inl '' U i b ∪ {Sum.inr i}) = U i b:=by
      ext x
      constructor
      · rintro (⟨x',hx,r⟩|h)
        · exact Sum.inl_injective r ▸ hx
        · cases h
      · intro h
        exact Or.inl ⟨x,h,rfl⟩
    rwa [e]
  · intro j h
    have same:j=i:=by
      rcases h with ⟨x,_,h⟩|h
      · cases h
      · exact Sum.inr_injective h
    subst j
    exact ⟨b,cb,subset_union_left⟩
/-- The compact-carrier calculation does not silently declare the
new points Hausdorff. Separation from each old point is equivalent
to a genuine original open neighborhood avoided by a late tail.
This isolates the familiar proper-end condition from mere coverage. -/
theorem c30r_actual_marked_end_compactification_is_Hausdorff_exactly_when_its_real_tail_avoids_a_neighborhood_of_every_old_point
    [T2Space X] (c:I→ℝ) (U:I→ℝ→Set X) (mono:∀i,Antitone (U i))
    (tailOpen:∀i r,c i≤r→IsOpen (U i r))
    (apart:Pairwise (fun i j=>Disjoint (U i (c i)) (U j (c j)))) :
    letI:TopologicalSpace (X⊕I):=c30rActualOldCutEndCapTopology c U mono
    T2Space (X⊕I) ↔
      ∀x:X,∀i:I,∃r:ℝ,c i≤r ∧ ∃ V:Set X,IsOpen V ∧ x∈V ∧ Disjoint V (U i r) := by
  letI:TopologicalSpace (X⊕I):=c30rActualOldCutEndCapTopology c U mono
  let e:X→X⊕I:=Sum.inl
  let d:I→X⊕I:=Sum.inr
  have em:IsOpenEmbedding e:=c30r_actual_old_carrier_embeds_as_the_unchanged_open_part_of_its_marked_compactification c U mono
  constructor
  · intro t x i
    letI:=t
    have ne:e x≠d i:=by intro z;cases z
    obtain ⟨A,B,Ao,Bo,xA,iB,ab⟩:=t2_separation ne
    have hb:∀j,d j∈B→∃r:ℝ,c j≤r ∧ (e '' U j r)⊆B:=Bo.2
    obtain ⟨r,cr,rB⟩:=hb i iB
    refine ⟨r,cr,e ⁻¹' A,Ao.preimage em.continuous,xA,?_⟩
    exact disjoint_left.mpr (fun y h yU=>disjoint_left.mp ab h (rB ⟨y,yU,rfl⟩))
  · intro sep
    let O:=fun i r=>(e '' U i r)∪{d i}
    have op (i:I) (r:ℝ) (cr:c i≤r) : IsOpen (O i r) :=
      c30r_the_late_actual_end_and_its_unique_added_point_are_one_open_cap c U mono i r cr (tailOpen i r cr)
    have both (x:X) (i:I) :
        ∃A B:Set (X⊕I),IsOpen A ∧ IsOpen B ∧ e x∈A ∧ d i∈B ∧ Disjoint A B := by
      obtain ⟨r,cr,V,Vo,xV,no⟩:=sep x i
      refine ⟨e '' V,O i r,em.isOpenMap _ Vo,op i r cr,⟨x,xV,rfl⟩,Or.inr rfl,?_⟩
      apply disjoint_left.mpr
      rintro _ ⟨y,hy,rfl⟩ (⟨z,hz,rel⟩|bad)
      · have eq:z=y:=Sum.inl_injective rel
        exact disjoint_left.mp no hy (eq ▸ hz)
      · cases bad
    refine ⟨?_⟩
    intro x y hxy
    cases x with
    | inl x =>
      cases y with
      | inl y => exact separated_by_isOpenEmbedding em (fun k=>hxy (congrArg e k))
      | inr i => exact both x i
    | inr i =>
      cases y with
      | inl x =>
        obtain ⟨A,B,ao,bo,xA,iB,bar⟩:=both x i
        exact ⟨B,A,bo,ao,iB,xA,bar.symm⟩
      | inr j =>
        have ne:i≠j:=fun q=>hxy (congrArg d q)
        refine ⟨O i (c i),O j (c j),op i _ le_rfl,op j _ le_rfl,Or.inr rfl,Or.inr rfl,?_⟩
        apply disjoint_left.mpr
        intro z zi zj
        rcases zi with ⟨u,ui,rfl⟩|zi
        · rcases zj with ⟨v,vj,eq⟩|bad
          · have vu:v=u:=Sum.inl_injective eq
            exact disjoint_left.mp (apart ne) ui (vu ▸ vj)
          · cases bad
        · have zi':z=d i:=zi
          subst z
          rcases zj with ⟨v,vj,bad⟩|bad
          · cases bad
          · exact ne (Sum.inr_injective bad)

#print axioms c30r_actual_marked_end_compactification_is_Hausdorff_exactly_when_its_real_tail_avoids_a_neighborhood_of_every_old_point

end FiniteCaps

universe u v
variable {M:Type u} {S:Type v} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Compactness of the actual closed cofinal remainder makes the
union of the deep tails open in the original closure. Individually
they are open in the very same union, because the original cut is
embedded and each actual AF chart has an open site in that cut. -/
theorem ClassificationInput.each_late_AF_tail_is_open_in_the_identical_old_closure_after_the_true_compact_remainder_is_paid
    (H:ClassificationInput (M:=M) (S:=S)) (b:Fin H.endCount→ℝ)
    (left:∀i,(H.finiteEnds i).R₀<b i)
    (core:IsCompact (closure (range H.cut.inclusion) \ ⋃i,endTail (H.finiteEnds i).ι (b i))) :
    let C:=closure (range H.cut.inclusion)
    ∀i,IsOpen ((Subtype.val:C→M) ⁻¹' endTail (H.finiteEnds i).ι (b i)) := by
  let _ : T2Space M := H.hausdorff
  intro C i
  let V:=⋃j,endTail (H.finiteEnds j).ι (b j)
  let e:=H.finiteEnds i
  let Q:=e.site ∩ e.cutChartInverse ⁻¹' {x:SpaceModel|b i<‖x‖}
  have QO:IsOpen Q:=e.chartInverseSmooth.continuousOn.isOpen_inter_preimage e.site_open
    (isOpen_lt continuous_const continuous_norm)
  have Ind : @IsOpen S (TopologicalSpace.induced H.cut.inclusion inferInstance) Q :=
    H.cut.embedding.isInducing.eq_induced ▸ QO
  obtain ⟨O,Oo,OQ⟩:=isOpen_induced_iff.mp Ind
  have Ueq : (Subtype.val:C→M) ⁻¹' V=((Subtype.val:C→M) ⁻¹' (C \ V))ᶜ := by
    ext x
    exact ⟨fun h no=>no.2 h,fun h=>by by_contra without;exact h ⟨x.property,without⟩⟩
  have Uo:IsOpen ((Subtype.val:C→M) ⁻¹' V):=by
    rw [Ueq]
    exact (core.isClosed.preimage continuous_subtype_val).isOpen_compl
  have repr : (Subtype.val:C→M) ⁻¹' endTail e.ι (b i)=
      ((Subtype.val:C→M) ⁻¹' V)∩((Subtype.val:C→M) ⁻¹' O):=by
    ext x
    constructor
    · rintro ⟨y,hy,eq⟩
      have far:e.R₀<‖y‖:=(left i).trans hy
      refine ⟨mem_iUnion.mpr ⟨i,y,hy,eq⟩,?_⟩
      have Y:e.cutChart y∈Q:=⟨e.chartTo far,by
        change b i<‖e.cutChartInverse (e.cutChart y)‖
        rw [e.chartLeft far]
        exact hy⟩
      have P:H.cut.inclusion (e.cutChart y)∈O := by
        change e.cutChart y∈H.cut.inclusion ⁻¹' O
        rwa [OQ]
      have X:H.cut.inclusion (e.cutChart y)=x.val := (e.sameCut far).symm.trans eq
      change x.val ∈ O
      rw [←X]
      exact P
    · rintro ⟨v,p⟩
      obtain ⟨j, y, hy, eq⟩:=mem_iUnion.mp v
      let A:=H.finiteEnds j
      have far:A.R₀<‖y‖:=(left j).trans hy
      have J:H.cut.inclusion (A.cutChart y)=x.val:=(A.sameCut far).symm.trans eq
      have qj:A.cutChart y∈Q:=by
        rw [←OQ]
        change H.cut.inclusion (A.cutChart y)∈O
        exact J.symm ▸ p
      let z:=e.cutChartInverse (A.cutChart y)
      have hz:b i<‖z‖:=qj.2
      have he:e.ι z=x.val:=by
        rw [e.sameCut ((left i).trans hz),Function.comp_apply,e.chartRight qj.1,J]
      exact ⟨z,hz,he⟩
  rw [repr]
  exact Uo.inter (Oo.preimage continuous_subtype_val)

def ClassificationInput.HasItsOriginalFiniteAFPointCapDecomposition
    (H:ClassificationInput (M:=M) (S:=S)) : Prop :=
  let C:=closure (range H.cut.inclusion)
  ∃ (Y:Type u) (top:TopologicalSpace Y),
    letI:=top
    ∃ (_:CompactSpace Y)
      (e:C→Y) (cap:Fin H.endCount→Y) (b:Fin H.endCount→ℝ),
      IsEmbedding e ∧ cap.Injective ∧ (∀y:Y,y∈range e ∨ y∈range cap) ∧
      Disjoint (range e) (range cap) ∧ (∀i,(H.finiteEnds i).R₀<b i) ∧
      ∀i,IsOpen ((e '' ((Subtype.val:C→M) ⁻¹' endTail (H.finiteEnds i).ι (b i))) ∪ {cap i})

theorem ClassificationInput.the_same_actual_old_cofinal_core_and_the_same_original_finite_AF_cap_decomposition_are_equivalent
    (H:ClassificationInput (M:=M) (S:=S)) :
    H.OriginalMarkedCofinalCore ↔ H.HasItsOriginalFiniteAFPointCapDecomposition := by
  constructor
  · intro core
    obtain ⟨c,left,late⟩:=H.original_marked_cofinal_core_extends_to_all_later_cutoffs core
    let C:=closure (range H.cut.inclusion)
    let U:=fun (i:Fin H.endCount) (r:ℝ)=>(Subtype.val:C→M) ⁻¹' endTail (H.finiteEnds i).ι r
    have mono:∀i,Antitone (U i):=by
      intro i r s rs p hp
      obtain ⟨x,hx,he⟩:=hp
      exact ⟨x,rs.trans_lt hx,he⟩
    have native:∀r:Fin H.endCount→ℝ,(∀i,c i≤r i)→IsCompact ((⋃i,U i (r i))ᶜ:Set C):=by
      intro r cr
      refine Subtype.isCompact_iff.mpr ?_
      have eq:(Subtype.val:C→M) '' ((⋃i,U i (r i))ᶜ:Set C)=
          C \ ⋃i,endTail (H.finiteEnds i).ι (r i):=by
        ext x
        constructor
        · rintro ⟨y,hy,rfl⟩
          refine ⟨y.property,?_⟩
          intro h
          obtain ⟨i,hi⟩:=mem_iUnion.mp h
          exact hy (mem_iUnion.mpr ⟨i,hi⟩)
        · rintro ⟨hx,h⟩
          refine ⟨⟨x,hx⟩,?_,rfl⟩
          intro a
          obtain ⟨i,hi⟩:=mem_iUnion.mp a
          exact h (mem_iUnion.mpr ⟨i,hi⟩)
      rw [eq]
      exact late r cr
    let Y:=C⊕Fin H.endCount
    let tp:=c30rActualOldCutEndCapTopology c U mono
    refine ⟨Y,tp,c30r_actual_finite_old_end_cap_carrier_is_compact_when_all_cofinal_closed_remainders_are_compact c U mono native,
      Sum.inl,Sum.inr,c,(c30r_actual_old_carrier_embeds_as_the_unchanged_open_part_of_its_marked_compactification c U mono).isEmbedding,
      Sum.inr_injective,?_,?_,left,?_⟩
    · rintro (x|i)
      · exact Or.inl ⟨x,rfl⟩
      · exact Or.inr ⟨i,rfl⟩
    · exact disjoint_left.mpr (by rintro z ⟨x,rfl⟩ ⟨i,e⟩;cases e)
    · intro i
      exact c30r_the_late_actual_end_and_its_unique_added_point_are_one_open_cap c U mono i (c i) le_rfl
        (H.each_late_AF_tail_is_open_in_the_identical_old_closure_after_the_true_compact_remainder_is_paid c left (late c fun _=>le_rfl) i)
  · rintro ⟨Y,top,comp,e,i,r,he,hi,cover,sep,left,caps⟩
    letI:=top
    letI:=comp
    exact H.a_genuine_finite_marked_compactification_of_the_old_cut_pays_its_exact_original_cofinal_core
      e he i cover sep r left caps

#print axioms c30r_actual_finite_old_end_cap_carrier_is_compact_when_all_cofinal_closed_remainders_are_compact
#print axioms ClassificationInput.each_late_AF_tail_is_open_in_the_identical_old_closure_after_the_true_compact_remainder_is_paid
#print axioms ClassificationInput.the_same_actual_old_cofinal_core_and_the_same_original_finite_AF_cap_decomposition_are_equivalent
end
end EMClassification
