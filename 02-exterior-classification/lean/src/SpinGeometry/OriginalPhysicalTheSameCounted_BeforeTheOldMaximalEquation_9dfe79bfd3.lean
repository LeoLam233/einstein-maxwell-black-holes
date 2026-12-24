import TOD2_C30R_ACTUAL_ONE_TRUE_FINITE_INNER_PRODUCT_FAMILY_AND_ITS_ORIGINAL_OPEN_END_CORE_PAY_THE_STATIC_TOPOLOGY_AND_THE_SAME_SIGNED_OUTER_SCALAR_M466

/-! The static development needs the actual physical end labels and a
compact cut, not the chart-registration choices of the old maximal
graph. The original signed round ADM chart and the genuine counted
inner products already give the entire topological receipt. The
old graph is subsequently used only for its physical lapse/mass. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric Tod4 RestHarmonic SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000

theorem the_same_genuine_counted_spherical_products_and_one_compact_round_cut_supply_the_complete_static_end_topology_before_the_old_maximal_equation
    {Q Ω : Type*} [TopologicalSpace Q] [TopologicalSpace Ω] [CompactSpace Ω]
    {k : ℕ} (out : OpenPartialHomeomorph Q SpaceModel) (R₀ : ℝ)
    (outTarget : {y : SpaceModel | R₀≤‖y‖}⊆out.target)
    (I : Fin k→OpenPartialHomeomorph Q (ℝ×Ω)) (start low : Fin k→ℝ)
    (st : ∀i,low i<start i)
    (val : ∀i,(I i).target=Ioi (low i)×ˢ(univ : Set Ω))
    (closed : ∀i,IsClosed {q|q∈(I i).source ∧ start i≤(I i q).1})
    (sep : Pairwise (fun i j=>Disjoint (I i).source (I j).source))
    (base : IsCompact {q|¬(q∈out.source ∧ R₀<‖out q‖) ∧
      ∀i,¬(q∈(I i).source ∧ start i<(I i q).1)}) :
    ∃ E : KnActualStaticEndTopologicalReceipt out.symm R₀ k Ω,
      (∀i,E.cylinder i=(I i).symm) ∧ (∀i,E.start i=start i) ∧
      ∀i s,start i≤s→actualRecoveryTail (E.cylinder i) s={q|q∈(I i).source ∧ s<(I i q).1} := by
  classical
  let Core : Set Q := {q|¬(q∈out.source ∧ R₀<‖out q‖) ∧
    ∀i,¬(q∈(I i).source ∧ start i<(I i q).1)}
  have compactK : IsCompact Core := base
  have cover (q : Q) : q∈Core ∨ (q∈out.source ∧ R₀≤‖out q‖) ∨
      ∃i,q∈(I i).source ∧ start i≤(I i q).1 := by
    by_cases h : q∈out.source ∧ R₀<‖out q‖
    · exact Or.inr (Or.inl ⟨h.1,h.2.le⟩)
    · by_cases t : ∃i,q∈(I i).source ∧ start i<(I i q).1
      · obtain ⟨i,hi,ti⟩ := t
        exact Or.inr (Or.inr ⟨i,hi,ti.le⟩)
      · exact Or.inl ⟨h,fun i hi=>t ⟨i,hi⟩⟩

  let U := fun i=> (I i).source
  let read := fun i (q:Q)=>(I i q).1
  let T := fun i s=>{q:Q|q∈U i ∧ s<read i q}
  let closedStep := fun i s=>{q:Q|q∈U i ∧ s≤read i q}
  let outerTail:=fun R=>{q:Q|q∈out.source ∧ R<‖out q‖}
  have target(i:Fin k)(s:ℝ)(h:low i<s)(a:Ω):(s,a)∈(I i).target:=by
    rw [val i];exact ⟨h,mem_univ _⟩
  have cut(i:Fin k)(s:ℝ)(hs:start i≤s):actualRecoveryTail (I i).symm s=T i s:=by
    ext q;constructor
    · rintro ⟨⟨t,a⟩,⟨h,_⟩,rfl⟩
      have tt:=target i t (((st i).trans_le hs).trans (show s<t from h)) a
      exact ⟨(I i).map_target tt,by change s<((I i) ((I i).symm (t,a))).1; rw [(I i).right_inv tt];exact h⟩
    · intro h
      exact ⟨I i q,⟨h.2,mem_univ _⟩,(I i).left_inv h.1⟩
  have cutClosed(i:Fin k)(s:ℝ)(hs:start i≤s):
      actualRecoveryTail (I i).symm s ∪ actualRecoveryTransverseCut (I i).symm s=closedStep i s:=by
    rw [cut i s hs]
    ext q;constructor
    · rintro (h|⟨⟨t,a⟩,⟨ht,_⟩,rfl⟩)
      · exact ⟨h.1,h.2.le⟩
      · have h : t=s := ht
        subst t
        have tt:=target i s ((st i).trans_le hs) a
        exact ⟨(I i).map_target tt,by change s≤((I i) ((I i).symm (s,a))).1;rw [(I i).right_inv tt]⟩
    · intro h
      rcases lt_or_eq_of_le h.2 with hh|hh
      · exact Or.inl ⟨h.1,hh⟩
      · exact Or.inr ⟨I i q,⟨hh.symm,mem_univ _⟩,(I i).left_inv h.1⟩
  have openT(i:Fin k)(s:ℝ):IsOpen (T i s):=
    (I i).continuousOn.fst.isOpen_inter_preimage (I i).open_source isOpen_Ioi
  have openD(i:Fin k)(s:ℝ)(hs:start i≤s):IsOpen (closedStep i s)ᶜ:=by
    have eq:(closedStep i s)ᶜ=(closedStep i (start i))ᶜ ∪ {q:Q|q∈U i ∧ read i q<s}:=by
      ext q;constructor
      · intro h
        by_cases H:q∈closedStep i (start i)
        · exact Or.inr ⟨H.1,lt_of_not_ge (fun hh=>h ⟨H.1,hh⟩)⟩
        · exact Or.inl H
      · rintro (h|h) j
        · exact h ⟨j.1,hs.trans j.2⟩
        · exact (not_le_of_gt h.2) j.2
    rw [eq]
    exact (closed i).isOpen_compl.union
      ((I i).continuousOn.fst.isOpen_inter_preimage (I i).open_source isOpen_Iio)
  have outerEq(R:ℝ)(h:R₀≤R)(n:ℕ):actualWrittenOuterTail out.symm R n=outerTail (R+(n:ℝ)):=by
    unfold actualWrittenOuterTail
    ext q;constructor
    · rintro ⟨y,hy,rfl⟩
      have hh:R₀≤‖y‖ := h.trans ((le_add_of_nonneg_right (Nat.cast_nonneg n)).trans hy.le)
      have tg:=outTarget hh
      exact ⟨out.map_target tg,by change R+(n:ℝ)<‖out (out.symm y)‖;rw [out.right_inv tg];exact hy⟩
    · intro hq
      exact ⟨out q,hq.2,out.left_inv hq.1⟩
  have compactEvery(R:ℝ)(RR:R₀≤R)(n:ℕ):
      IsCompact ((⋃i,actualRecoveryTail (I i).symm (start i+(n:ℝ))) ∪ actualWrittenOuterTail out.symm R n)ᶜ:=by
    let c:=fun i=>start i+(n:ℝ)
    let r:=R+(n:ℝ)
    have cr(i:Fin k):start i≤c i:=le_add_of_nonneg_right (Nat.cast_nonneg n)
    have rr:R₀≤r:=RR.trans (le_add_of_nonneg_right (Nat.cast_nonneg n))
    let J:=fun i=>Icc (start i) (c i) ×ˢ (univ:Set Ω)
    let J₀:={y:SpaceModel | R₀≤‖y‖ ∧ ‖y‖≤r}
    have ji(i:Fin k):J i⊆(I i).target:=fun w h=>target i w.1 ((st i).trans_le h.1.1) w.2
    have jI(i:Fin k):IsCompact ((I i).symm '' J i):=
      (isCompact_Icc.prod isCompact_univ).image_of_continuousOn ((I i).continuousOn_symm.mono (ji i))
    have j₀:IsCompact (out.symm '' J₀):=by
      have c0:IsCompact J₀:=by
        rw [show J₀=closedBall (0:SpaceModel) r ∩ {y:SpaceModel|R₀≤‖y‖} by
          ext x;simp only [J₀,mem_setOf_eq,mem_inter_iff,mem_closedBall_zero_iff];exact and_comm]
        exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
      exact c0.image_of_continuousOn (out.continuousOn_symm.mono (fun _ hh=>outTarget hh.1))
    have eq:(⋃i,actualRecoveryTail (I i).symm (start i+(n:ℝ))) = ⋃i,T i (c i):=by
      congr 1
      funext i
      exact cut i (c i) (cr i)
    rw [eq,outerEq R RR n]
    change IsCompact ((⋃i,T i (c i)) ∪ outerTail r)ᶜ
    have oc:IsOpen (outerTail r):=out.continuousOn.norm.isOpen_inter_preimage out.open_source isOpen_Ioi
    refine ((compactK.union j₀).union (isCompact_iUnion jI)).of_isClosed_subset
      ((isOpen_iUnion (fun i=>openT i (c i))).union oc).isClosed_compl ?_
    intro q hq
    rcases cover q with ink|outQ|⟨i,inQ,hQ⟩
    · exact Or.inl (Or.inl ink)
    · have hh:‖out q‖≤r := le_of_not_gt (fun z=>hq (Or.inr ⟨outQ.1,z⟩))
      exact Or.inl (Or.inr ⟨out q,⟨outQ.2,hh⟩,out.left_inv outQ.1⟩)
    · have hh:read i q≤c i := le_of_not_gt (fun z=>hq (Or.inl (mem_iUnion.mpr ⟨i,inQ,z⟩)))
      exact Or.inr (mem_iUnion.mpr ⟨i,I i q,⟨⟨hQ,hh⟩,mem_univ _⟩,(I i).left_inv inQ⟩)
  let E:KnActualStaticEndTopologicalReceipt out.symm R₀ k Ω:={
    cylinder:=fun i=>(I i).symm
    height:=read
    start:=start
    cont:=fun i=>(I i).continuousOn_symm.mono (fun w hw=>target i w.1 ((st i).trans_le hw.1) w.2)
    ht:=fun i s hs u=>congrArg Prod.fst ((I i).right_inv (target i s ((st i).trans_le hs) u))
    tailOpen:=fun i s hs=>(cut i s hs).symm ▸ openT i s
    sideOpen:=fun i s hs=>(cutClosed i s hs).symm ▸ openD i s hs
    separate:=by intro i j ij s t hs ht; rw [cut i s hs,cut j t ht];exact (sep ij).mono (fun _ h=>h.1) (fun _ h=>h.1)
    compactCore:=compactEvery }
  exact ⟨E,fun _=>rfl,fun _=>rfl,cut⟩

#print axioms the_same_genuine_counted_spherical_products_and_one_compact_round_cut_supply_the_complete_static_end_topology_before_the_old_maximal_equation
end
end EMClassification.Tod3.Recovery
