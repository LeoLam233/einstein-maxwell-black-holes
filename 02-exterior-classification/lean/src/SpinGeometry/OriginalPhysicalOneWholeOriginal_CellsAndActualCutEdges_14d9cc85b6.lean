import C30RSeatSpin.OriginalPhysicalEachOriginalMarkFreeSlabIsItsOwnFiniteDisjointFamilyOfTrueOpenPolygonCellsR2
import C30RSeatSpin.OriginalPhysicalEveryActualMarkedCutLineHasItsOwnFiniteVerticalEdgesWithTrueOriginalEndpointsR2

/-! Assemble all consecutive original horizontal slabs within one and the
same physical face. The finite family of true open polygon cells covers
exactly the part off the actual cut lines. Each cut line has its own
finite genuine interval roster with endpoints on the original frontier.
The extreme horizontal positions are paid by actual frontier hits, so
there is no fictitious unbounded slab or additional boundary component.
-/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "E" => OriginalNativeAnglePlane

structure ActualWholeProjectedAngularFaceCells (V : Set E) (M : Set ℝ) where
  finiteMarks : M.Finite
  cells : Set (Set E)
  finiteCells : cells.Finite
  disjointCells : cells.PairwiseDisjoint id
  exactOpenCells : V∩(Prod.fst ⁻¹' Mᶜ)=(⋃ U∈cells,U)
  realCell : ∀U∈cells,Nonempty (ActualMarkedSlabBandPrice V U)
  edges : ℝ→Set (ℝ×ℝ)
  finiteEdge : ∀ x∈M,(edges x).Finite
  disjointEdge : ∀ x∈M,(edges x).PairwiseDisjoint (fun p=>Ioo p.1 p.2)
  exactLine : ∀ x∈M,(fun y:ℝ=>(x,y)) ⁻¹' V=⋃ p∈edges x,Ioo p.1 p.2
  trueEdge : ∀ x∈M,∀ p∈edges x,p.1<p.2 ∧
    (x,p.1)∈frontier V ∧ (x,p.2)∈frontier V ∧
    closure ((fun y:ℝ=>(x,y)) '' Ioo p.1 p.2)=(fun y:ℝ=>(x,y)) '' Icc p.1 p.2 ∧
    ∃ e : Icc p.1 p.2 ≃ₜ ((fun y:ℝ=>(x,y)) '' Icc p.1 p.2),
      ∀ t,(e t).val=(x,t.val)

private theorem every_actual_face_point_has_frontier_on_both_sides_of_its_own_horizontal_line
    {V : Set E} (Vo : IsOpen V) (Vc : IsCompact (closure V)) (p : E) (hp : p∈V) :
    (∃ l<p.1,(l,p.2)∈frontier V) ∧ ∃ h>p.1,(h,p.2)∈frontier V := by
  let path (t : ℝ) : E := (t,p.2)
  have pathC : Continuous path := continuous_id.prodMk continuous_const
  let Q := path ⁻¹' V
  have Qo : IsOpen Q := Vo.preimage pathC
  have lineClosure : closure Q⊆path ⁻¹' closure V :=
    closure_minimal (fun t ht=>subset_closure ht) (isClosed_closure.preimage pathC)
  have J : IsCompact (Prod.fst '' closure V) := Vc.image continuous_fst
  obtain ⟨l,lo⟩ := J.bddBelow
  obtain ⟨h,hi⟩ := J.bddAbove
  have Qc : IsCompact (closure Q) := isCompact_Icc.of_isClosed_subset isClosed_closure (fun t ht=>
    let event : t∈Prod.fst '' closure V := ⟨path t,lineClosure ht,rfl⟩
    ⟨lo event,hi event⟩)
  have front (t : ℝ) (ht : t∈frontier Q) : path t∈frontier V := by
    refine ⟨lineClosure ht.1,?_⟩
    intro inV
    have tQ : t∈Q := (show path t∈V from interior_subset inV)
    exact ht.2 (Qo.interior_eq.symm ▸ tQ)
  obtain ⟨⟨l',lp,lf⟩,h',ph,hf⟩ := true_open_bounded_real_physical_fibre_has_frontier_on_each_side Q Qo Qc p.1 hp
  exact ⟨⟨l',lp,front l' lf⟩,⟨h',ph,front h' hf⟩⟩

theorem ActualProjectedAngularFaceRoster.one_full_original_face_has_its_complete_finite_open_polygon_and_cut_edge_rosters
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
    {P : Finset X} {D : X→ActualOriginalNativeAngularDiscSeed X} {r : X→ℝ}
    (H : ActualOriginalAngularNativeCircleArrangement P D r) (q : X)
    (R : ActualProjectedAngularFaceRoster
      (connectedComponentIn (originalActualAngularContourComplement P D r) q)) :
    let V := R.read '' connectedComponentIn (originalActualAngularContourComplement P D r) q
    let M := R.actualVerticalMark ∪ (fun z=>(R.read z).1) '' originalAngularRealContourCrossings P D r
    Nonempty (ActualWholeProjectedAngularFaceCells V M) := by
  classical
  intro V M
  have Mf : M.Finite := R.actual_vertical_marks_are_finite.union
    ((the_original_angular_real_crossing_set_is_finite H).image _)
  let J := OriginalAngularMarkedParameterGaps M
  have Jf : J.Finite := (Mf.prod Mf).subset (fun _ h=>⟨h.1,h.2.1⟩)
  letI : Fintype J := Jf.fintype
  have sl (j : J) :=
    R.each_actual_original_mark_free_slab_has_its_finite_disjoint_family_of_true_open_bands_with_full_polygon_closures
      H q j.val.1 j.val.2 j.property.2.2.1 j.property.2.2.2
  choose S Sf Sd cover model using sl
  let All := ⋃j:J,S j
  have Af : All.Finite := Set.finite_iUnion Sf
  have bracketing (z : E) (hz : z∈frontier V) :
      (∃ l∈M,l≤z.1) ∧ ∃ h∈M,z.1≤h := by
    change z∈frontier (R.read '' connectedComponentIn (originalActualAngularContourComplement P D r) q) at hz
    rw [R.genuine] at hz
    rcases hz with point|arc
    · have h : z.1∈M := Or.inl (Or.inl ⟨z,point,rfl⟩)
      exact ⟨⟨z.1,h,le_rfl⟩,⟨z.1,h,le_rfl⟩⟩
    · obtain ⟨g,hg⟩ := mem_iUnion.mp arc
      obtain ⟨news,t,rfl⟩ := mem_iUnion.mp hg
      have lower : g.lo∈M := Or.inl (Or.inr (mem_iUnion.mpr ⟨g,mem_iUnion.mpr ⟨news,mem_insert _ _⟩⟩))
      have upper : g.hi∈M := Or.inl (Or.inr (mem_iUnion.mpr ⟨g,mem_iUnion.mpr
        ⟨news,mem_insert_of_mem _ (mem_singleton _)⟩⟩))
      exact ⟨⟨g.lo,lower,t.property.1⟩,⟨g.hi,upper,t.property.2⟩⟩
  have memSlab (p : E) (hp : p∈V) (hn : p.1∉M) : ∃ j : J,p.1∈Ioo j.val.1 j.val.2 := by
    obtain ⟨⟨l,lp,lf⟩,h,ph,hf⟩ :=
      every_actual_face_point_has_frontier_on_both_sides_of_its_own_horizontal_line R.openImage R.compactClosure p hp
    obtain ⟨⟨a,am,al⟩,_⟩ := bracketing (l,p.2) lf
    obtain ⟨_,b,bm,hb⟩ := bracketing (h,p.2) hf
    obtain ⟨j,hj,interval⟩ :=
      the_finite_true_line_marks_give_a_consecutive_gap_at_every_strictly_bracketed_nonmark Mf
        (al.trans_lt lp) (ph.trans_le hb) am bm hn
    exact ⟨⟨j,hj⟩,interval⟩
  have onCell (j : J) (U : Set E) (hU : U∈S j) {p : E} (hp : p∈U) :
      p∈V∩(Prod.fst ⁻¹' Ioo j.val.1 j.val.2) :=
    (cover j).symm ▸ mem_iUnion.mpr ⟨U,mem_iUnion.mpr ⟨hU,hp⟩⟩
  have Ad : All.PairwiseDisjoint id := by
    intro U u W w ne
    obtain ⟨j,hj⟩ := mem_iUnion.mp u
    obtain ⟨k,hk⟩ := mem_iUnion.mp w
    by_cases e : j=k
    · subst k
      exact Sd j hj hk ne
    · apply Set.disjoint_left.mpr
      intro p hU hW
      have same := two_true_marked_consecutive_gaps_with_an_interior_overlap_are_the_same
        M j.property k.property (onCell j U hj hU).2 (onCell k W hk hW).2
      exact e (Subtype.ext same)
  have Aimage : V∩(Prod.fst ⁻¹' Mᶜ)=(⋃ U∈All,U) := by
    ext p
    constructor
    · rintro ⟨hp,hn⟩
      obtain ⟨j,h⟩ := memSlab p hp hn
      have pU : p∈⋃ U∈S j,U := (cover j) ▸ ⟨hp,h⟩
      obtain ⟨U,hU⟩ := mem_iUnion.mp pU
      obtain ⟨Uj,Uhp⟩ := mem_iUnion.mp hU
      exact mem_iUnion.mpr ⟨U,mem_iUnion.mpr ⟨mem_iUnion.mpr ⟨j,Uj⟩,Uhp⟩⟩
    · intro h
      obtain ⟨U,u⟩ := mem_iUnion.mp h
      obtain ⟨uAll,hU⟩ := mem_iUnion.mp u
      obtain ⟨j,hj⟩ := mem_iUnion.mp uAll
      have seen := onCell j U hj hU
      exact ⟨seen.1,fun mark=>Set.disjoint_left.mp j.property.2.2.2 seen.2 mark⟩
  have actualCut (x : ℝ) := R.each_actual_vertical_cut_fibre_is_its_own_finite_disjoint_family_of_real_edges x
  choose line lineF lineD lineC lineRead using actualCut
  refine ⟨⟨Mf,All,Af,Ad,Aimage,?_,line,fun x _=>lineF x,fun x _=>lineD x,
    fun x _=>lineC x,fun x _=>lineRead x⟩⟩
  intro U hu
  obtain ⟨j,hj⟩ := mem_iUnion.mp hu
  exact model j U hj

#print axioms ActualProjectedAngularFaceRoster.one_full_original_face_has_its_complete_finite_open_polygon_and_cut_edge_rosters
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin

