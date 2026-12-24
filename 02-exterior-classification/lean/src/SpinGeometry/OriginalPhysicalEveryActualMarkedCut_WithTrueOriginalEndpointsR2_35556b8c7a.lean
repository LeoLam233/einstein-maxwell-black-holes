import C30RSeatSpin.OriginalPhysicalTheEntireActualChartedAngularFaceHasOneFiniteExactVerticalFrontierRosterR2

/-! At an actual marked horizontal value, the cut line through the same
face consists of finitely many disjoint open intervals. Each endpoint
belongs to the original physical frontier in this very chart. There is
no artificial outer vertical ray, because the true face closure is
compact. The closed interval of each edge is its genuine physical
embedding. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "E" => OriginalNativeAnglePlane

theorem the_finite_true_line_marks_give_a_consecutive_gap_at_every_strictly_bracketed_nonmark
    {T : Set ℝ} (Tf : T.Finite) {x l h : ℝ} (xl : l<x) (xh : x<h)
    (lT : l∈T) (hT : h∈T) (nx : x∉T) :
    ∃ p∈OriginalAngularMarkedParameterGaps T,x∈Ioo p.1 p.2 := by
  classical
  let L := Tf.toFinset.filter fun t=>t<x
  let H := Tf.toFinset.filter fun t=>x<t
  have Ln : L.Nonempty := ⟨l,Finset.mem_filter.mpr ⟨Tf.mem_toFinset.mpr lT,xl⟩⟩
  have Hn : H.Nonempty := ⟨h,Finset.mem_filter.mpr ⟨Tf.mem_toFinset.mpr hT,xh⟩⟩
  obtain ⟨u,ux⟩ := Finset.mem_filter.mp (Finset.max'_mem L Ln)
  obtain ⟨v,xv⟩ := Finset.mem_filter.mp (Finset.min'_mem H Hn)
  refine ⟨(L.max' Ln,H.min' Hn),⟨Tf.mem_toFinset.mp u,Tf.mem_toFinset.mp v,ux.trans xv,?_⟩,ux,xv⟩
  apply Set.disjoint_left.mpr
  intro z hz h
  rcases lt_trichotomy z x with lt|eq|gt
  · exact hz.1.not_ge (Finset.le_max' L z (Finset.mem_filter.mpr ⟨Tf.mem_toFinset.mpr h,lt⟩))
  · exact nx (eq ▸ h)
  · exact hz.2.not_ge (Finset.min'_le H z (Finset.mem_filter.mpr ⟨Tf.mem_toFinset.mpr h,gt⟩))

theorem true_open_bounded_real_physical_fibre_has_frontier_on_each_side
    (W : Set ℝ) (Wo : IsOpen W) (K : IsCompact (closure W))
    (y : ℝ) (hy : y∈W) : (∃ l<y,l∈frontier W) ∧ ∃ h>y,h∈frontier W := by
  have m : (closure W).Nonempty := ⟨y,subset_closure hy⟩
  obtain ⟨l,lc,lmin⟩ := K.exists_isMinOn m continuous_id.continuousOn
  obtain ⟨h,hc,hmax⟩ := K.exists_isMaxOn m continuous_id.continuousOn
  have wl : l∉W := by
    intro lW
    obtain ⟨δ,dp,inside⟩ := Metric.isOpen_iff.mp Wo l lW
    have before : l-δ/2∈Metric.ball l δ := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      exact ⟨by linarith,by linarith⟩
    have use : l≤l-δ/2 := lmin (subset_closure (inside before))
    linarith
  have wh : h∉W := by
    intro hW
    obtain ⟨δ,dp,inside⟩ := Metric.isOpen_iff.mp Wo h hW
    have later : h+δ/2∈Metric.ball h δ := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      exact ⟨by linarith,by linarith⟩
    have use : h+δ/2≤h := hmax (subset_closure (inside later))
    linarith
  exact ⟨⟨l,lt_of_le_of_ne (lmin (subset_closure hy)) (fun e=>wl (e.symm ▸ hy)),lc,fun e=>wl (interior_subset e)⟩,
         ⟨h,lt_of_le_of_ne (hmax (subset_closure hy)) (fun e=>wh (e ▸ hy)),hc,fun e=>wh (interior_subset e)⟩⟩

theorem two_true_marked_consecutive_gaps_with_an_interior_overlap_are_the_same
    (T : Set ℝ) {p q : ℝ×ℝ}
    (hp : p∈OriginalAngularMarkedParameterGaps T) (hq : q∈OriginalAngularMarkedParameterGaps T)
    {z : ℝ} (a : z∈Ioo p.1 p.2) (b : z∈Ioo q.1 q.2) : p=q := by
  apply Prod.ext
  · rcases lt_trichotomy p.1 q.1 with lt|same|gt
    · exact (Set.disjoint_left.mp hp.2.2.2 ⟨lt,b.1.trans a.2⟩ hq.1).elim
    · exact same
    · exact (Set.disjoint_left.mp hq.2.2.2 ⟨gt,a.1.trans b.2⟩ hp.1).elim
  · rcases lt_trichotomy p.2 q.2 with lt|same|gt
    · exact (Set.disjoint_left.mp hq.2.2.2 ⟨b.1.trans a.2,lt⟩ hp.2.1).elim
    · exact same
    · exact (Set.disjoint_left.mp hp.2.2.2 ⟨a.1.trans b.2,gt⟩ hq.2.1).elim

theorem ActualProjectedAngularFaceRoster.each_actual_vertical_cut_fibre_is_its_own_finite_disjoint_family_of_real_edges
    {X : Type*} [TopologicalSpace X] {F : Set X} (R : ActualProjectedAngularFaceRoster F) (x : ℝ) :
    let V := R.read '' F
    let line : ℝ→E := fun y=>(x,y)
    ∃ S : Set (ℝ×ℝ),S.Finite ∧ S.PairwiseDisjoint (fun p=>Ioo p.1 p.2) ∧
      line ⁻¹' V=(⋃ p∈S,Ioo p.1 p.2) ∧
      ∀p∈S,p.1<p.2 ∧ line p.1∈frontier V ∧ line p.2∈frontier V ∧
        closure (line '' Ioo p.1 p.2)=line '' Icc p.1 p.2 ∧
        ∃ e : Icc p.1 p.2 ≃ₜ (line '' Icc p.1 p.2),∀ t,(e t).val=line t.val := by
  classical
  intro V line
  have lineC : Continuous line := continuous_const.prodMk continuous_id
  let Y := line ⁻¹' V
  let T := line ⁻¹' frontier V
  have Tfin : T.Finite := by
    let sample (g : ActualClosedProjectedPhysicalContourArc) : Set ℝ :=
      if e : x∈Icc g.lo g.hi then {g.height ⟨x,e⟩} else ∅
    have small (g : ActualClosedProjectedPhysicalContourArc) : (sample g).Finite := by
      unfold sample
      split_ifs <;> simp
    apply ((R.finiteVertex.image Prod.snd).union (R.finiteGraphs.biUnion (fun g _=>small g))).subset
    intro y hy
    change line y∈frontier (R.read '' F) at hy
    rw [R.genuine] at hy
    rcases hy with v|g
    · exact Or.inl ⟨line y,v,rfl⟩
    · obtain ⟨f,hf⟩ := mem_iUnion.mp g
      obtain ⟨fg,u,eq⟩ := mem_iUnion.mp hf
      have xu : u.val=x := congrArg Prod.fst eq
      have own : x∈Icc f.lo f.hi := xu ▸ u.property
      have equal : (⟨x,own⟩ : Icc f.lo f.hi)=u := Subtype.ext xu.symm
      exact Or.inr (mem_iUnion.mpr ⟨f,mem_iUnion.mpr ⟨fg,by
        simp only [sample,dif_pos own,mem_singleton_iff,equal]
        exact (congrArg Prod.snd eq).symm⟩⟩)
  have openY : IsOpen Y := R.openImage.preimage lineC
  have closeLine : closure Y⊆line ⁻¹' closure V :=
    closure_minimal (fun y hy=>subset_closure hy) (isClosed_closure.preimage lineC)
  have frontY : frontier Y⊆T := by
    intro y hy
    refine ⟨closeLine hy.1,?_⟩
    intro interior
    have yY : y∈Y := (show line y∈V from interior_subset interior)
    exact hy.2 (openY.interior_eq.symm ▸ yY)
  have cY : IsCompact (closure Y) := by
    have stage : IsCompact (Prod.snd '' closure V) := R.compactClosure.image continuous_snd
    obtain ⟨l,hl⟩ := stage.bddBelow
    obtain ⟨h,hh⟩ := stage.bddAbove
    exact isCompact_Icc.of_isClosed_subset isClosed_closure (fun t ht=>
      let event : t∈Prod.snd '' closure V := ⟨line t,closeLine ht,rfl⟩
      ⟨hl event,hh event⟩)
  let S := {p | p∈OriginalAngularMarkedParameterGaps T ∧ Ioo p.1 p.2⊆Y}
  have Sf : S.Finite := (Tfin.prod Tfin).subset (fun _ h=>⟨h.1.1,h.1.2.1⟩)
  have dis : S.PairwiseDisjoint (fun p=>Ioo p.1 p.2) := by
    intro p hp q hq different
    exact Set.disjoint_left.mpr (fun ⦃z⦄ a b=>different
      (two_true_marked_consecutive_gaps_with_an_interior_overlap_are_the_same T hp.1 hq.1 a b))
  have Simage : Y=⋃p∈S,Ioo p.1 p.2 := by
    ext y
    constructor
    · intro hy
      obtain ⟨⟨l,ly,lF⟩,h,yh,hF⟩ := true_open_bounded_real_physical_fibre_has_frontier_on_each_side Y openY cY y hy
      have ny : y∉T := fun hm=>hm.2 (R.openImage.interior_eq.symm ▸ hy)
      obtain ⟨p,hp,inGap⟩ :=
        the_finite_true_line_marks_give_a_consecutive_gap_at_every_strictly_bracketed_nonmark Tfin ly yh (frontY lF) (frontY hF) ny
      have no : Ioo p.1 p.2⊆Y∪(closure Y)ᶜ := by
        intro t ht
        by_cases tY : t∈Y
        · exact Or.inl tY
        · exact Or.inr (fun c=>Set.disjoint_left.mp hp.2.2.2 ht
            (frontY ⟨c,fun i=>tY (interior_subset i)⟩))
      have sep : Disjoint Y (closure Y)ᶜ := Set.disjoint_left.mpr (by intro t ht hn; exact hn (subset_closure ht))
      have take : Ioo p.1 p.2⊆Y := isPreconnected_Ioo.subset_left_of_subset_union
        openY isClosed_closure.isOpen_compl sep no ⟨y,inGap,hy⟩
      exact mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨⟨hp,take⟩,inGap⟩⟩
    · intro h
      obtain ⟨p,pH⟩ := mem_iUnion.mp h
      obtain ⟨hp,zh⟩ := mem_iUnion.mp pH
      exact hp.2 zh
  refine ⟨S,Sf,dis,Simage,?_⟩
  intro p hp
  have ab := hp.1.2.2.1
  have cl : closure (line '' Ioo p.1 p.2)=line '' Icc p.1 p.2 := by
    apply le_antisymm (closure_minimal (image_mono Ioo_subset_Icc_self) (isCompact_Icc.image lineC).isClosed)
    rintro _ ⟨t,ht,rfl⟩
    have sub : Ioo p.1 p.2⊆line ⁻¹' closure (line '' Ioo p.1 p.2) :=
      fun u hu=>subset_closure ⟨u,hu,rfl⟩
    have c : t∈closure (Ioo p.1 p.2) := (closure_Ioo ab.ne).symm ▸ ht
    exact closure_minimal sub (isClosed_closure.preimage lineC) c
  let A := Icc p.1 p.2
  let B := line '' A
  let f (t : A) : B := ⟨line t.val,t.val,t.property,rfl⟩
  have fC : Continuous f := (lineC.comp continuous_subtype_val).subtype_mk _
  have fi : Injective f := fun s t eq=>Subtype.ext (congrArg (fun w : B=>w.val.2) eq)
  have fo : Surjective f := by
    rintro ⟨z,⟨t,ht,rfl⟩⟩
    exact ⟨⟨t,ht⟩,rfl⟩
  let G := Equiv.ofBijective f ⟨fi,fo⟩
  letI : CompactSpace A := isCompact_iff_compactSpace.mp isCompact_Icc
  have C : Continuous G := fC
  exact ⟨ab,hp.1.1,hp.1.2.1,cl,C.homeoOfEquivCompactToT2,fun _=>rfl⟩

#print axioms the_finite_true_line_marks_give_a_consecutive_gap_at_every_strictly_bracketed_nonmark
#print axioms true_open_bounded_real_physical_fibre_has_frontier_on_each_side
#print axioms two_true_marked_consecutive_gaps_with_an_interior_overlap_are_the_same
#print axioms ActualProjectedAngularFaceRoster.each_actual_vertical_cut_fibre_is_its_own_finite_disjoint_family_of_real_edges
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin

