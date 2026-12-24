import C30RSeatEndsTheTwoActualMissingStrataAndTheAttainedRemainderOfTheSameOriginalComponentHaveRelativelyCompactOpenNeighborhoodsWithTheOriginalSignsR2
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section

private theorem same_physical_full_period_open_kernel {C:Type*}[TopologicalSpace C]
    (F:StationaryFlow C)(fc:Continuous (fun z:ℝ×C=>F.eval z.1 z.2))(T:ℝ)(tp:0<T)
    (period:∀y,F.eval T y=y)(O:Set C)(op:IsOpen O):
    let G:Set C:={y | ∀s:ℝ,F.eval s y∈O}
    IsOpen G ∧ G⊆O ∧ ∀s y,F.eval s y∈G ↔ y∈G:=by
  classical
  intro G
  refine ⟨?_,fun y hy=>F.zero y ▸ hy 0,?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have product:(Icc (0:ℝ) T)×ˢ({y}:Set C) ⊆ (fun z:ℝ×C=>F.eval z.1 z.2) ⁻¹' O:=by
      rintro ⟨s,z⟩ ⟨_,hz⟩
      have eq:z=y:=hz
      subst z;exact hy s
    obtain ⟨I,V,_,ov,interval,nearby,box⟩:=generalized_tube_lemma isCompact_Icc isCompact_singleton (op.preimage fc) product
    refine Filter.mem_of_superset (ov.mem_nhds (nearby (mem_singleton y))) ?_
    intro y' vy s
    let f:=fun t:ℝ=>F.eval t y'
    have per:Function.Periodic f T:=by
      intro t;change F.eval (t+T) y'=F.eval t y';rw [F.add,period]
    have hm:f s∈range f:=mem_range_self s
    rw [←per.image_Icc tp 0] at hm
    obtain ⟨t,ht,eq⟩:=hm
    have h : F.eval t y'∈O:=box (show (t,y')∈I×ˢV from ⟨interval (by simpa using ht),vy⟩)
    change F.eval t y'=F.eval s y' at eq
    exact eq ▸ h
  · intro s y
    constructor
    · intro hy t
      have h:F.eval (t-s) (F.eval s y)∈O:=hy (t-s)
      simpa only [←F.add,sub_add_cancel] using h
    · intro hy t;rw [←F.add];exact hy _

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- C30R, 2306–2316.  Shrink the three ACTUAL chart carriers, keeping all
times of their common original angular period.  The two separated missing
extremities, all of their orbits, and the material middle band are in these
very same open rooms with compact closure. -/
theorem the_two_missing_sets_of_a_partly_attained_original_component_have_a_disjoint_open_refinement_preserving_every_true_time_and_a_compactly_contained_wholly_material_middle
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    (c:edgeComponents R.sectionSet)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))(U:Set (edgeOf R.sectionSet))
    (b:U→H.originalPhysicalSeparatedDoubleSurface)(dyn:NativeMixedLabelDynamics R P k U b)
    (ou:IsOpen U)(iu:∀s y,P s y∈U↔y∈U)(T:ℝ)(tp:0<T)(per:∀y∈c.val,P T y=y)
    (K V:Bool→Set (edgeOf R.sectionSet))(ex:c.val\U=K true∪K false)
    (dis:Disjoint (V true) (V false))(kc:∀i,IsCompact (K i))(kv:∀i,K i⊆V i)
    (vo:∀i,IsOpen (V i))(vs:∀i s y,y∈V i→P s y∈V i):
    ∃F:StationaryFlow ↥c.val,(∀s y,(F.eval s y).val=P s y.val) ∧
      ∃A:Bool→Set ↥c.val,∃W:Set ↥c.val,
       (∀i,IsOpen (A i) ∧ Subtype.val ⁻¹' K i⊆A i ∧ closure (A i)⊆Subtype.val ⁻¹' V i ∧
         IsCompact (closure (A i)) ∧ ∀s y,F.eval s y∈A i↔y∈A i) ∧
       Disjoint (closure (A true)) (closure (A false)) ∧ IsOpen W ∧
       IsCompact (closure W) ∧ closure W⊆Subtype.val ⁻¹' U ∧ (∀s y,F.eval s y∈W↔y∈W) ∧
       (univ:Set ↥c.val)⊆A true∪(A false∪W):=by
  classical
  letI :T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  obtain ⟨l,cl⟩:=c.property
  obtain ⟨oc,cc,cn⟩:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l
  have cO:IsClopen c.val:=cl ▸ oc
  have cK:IsCompact c.val:=cl ▸ cc
  letI :CompactSpace ↥c.val:=isCompact_iff_compactSpace.mp cK
  have stays(s:ℝ)(x:↥c.val):P s x.val∈c.val:=by
    let f:=fun t:ℝ=>P t x.val
    have fc:Continuous f:=dyn.motion.comp (continuous_id.prodMk continuous_const)
    exact cO.connectedComponent_subset x.property ((isPreconnected_range fc).subset_connectedComponent ⟨0,dyn.zero x.val⟩ ⟨s,rfl⟩)
  let F:StationaryFlow ↥c.val:=⟨fun s y=>⟨P s y.val,stays s y⟩,fun y=>Subtype.ext (dyn.zero y.val),fun s t y=>Subtype.ext (dyn.add s t y.val)⟩
  have fc:Continuous (fun z:ℝ×↥c.val=>F.eval z.1 z.2):=(dyn.motion.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have fp(y:↥c.val):F.eval T y=y:=Subtype.ext (per _ y.property)
  have kstay(i:Bool)(y:↥c.val)(h:y.val∈K i)(s:ℝ):(F.eval s y).val∈K i:=by
    have old:y.val∈c.val\U:=by rw [ex];cases i <;> simp_all
    have new:P s y.val∈c.val\U:=⟨stays _ _,fun inU=>old.2 ((iu _ _).mp inU)⟩
    rw [ex] at new
    have known:=vs i s y.val (kv i h)
    cases i
    · rcases new with p|p
      · exact (Set.disjoint_left.mp dis (kv true p) known).elim
      · exact p
    · rcases new with p|p
      · exact p
      · exact (Set.disjoint_left.mp dis known (kv false p)).elim
  obtain ⟨B,W₀,M₀,bs,_,_,_,_,_,_,_,_⟩:=the_missing_extremities_of_the_actual_R20_component_leave_a_compact_attained_middle_band_and_admit_disjoint_closure_shrinks_inside_the_two_original_material_rooms R c U ou K V ex dis kc kv vo
  let G:=fun O:Set ↥c.val=>{y | ∀s:ℝ,F.eval s y∈O}
  have kern(O:Set ↥c.val)(op:IsOpen O):IsOpen (G O) ∧ G O⊆O ∧ ∀s y,F.eval s y∈G O↔y∈G O:=
    same_physical_full_period_open_kernel F fc T tp fp O op
  let A:=fun i:Bool=>G (B i)
  have aopen(i:Bool):IsOpen (A i):=(kern _ (bs i).1).1
  have inA(i:Bool):Subtype.val ⁻¹' K i⊆A i:=fun x hx s=>(bs i).2.1 (kstay i x hx s)
  have inside(i:Bool):closure (A i)⊆Subtype.val ⁻¹' V i:=(closure_mono (kern _ (bs i).1).2.1).trans (bs i).2.2.1
  have ai(i:Bool)(s:ℝ)(y:↥c.val):F.eval s y∈A i↔y∈A i:=(kern _ (bs i).1).2.2 s y
  let M₁:Set ↥c.val:=(A true∪A false)ᶜ
  have mc:IsClosed M₁:=((aopen true).union (aopen false)).isClosed_compl
  have mat:M₁⊆Subtype.val ⁻¹' U:=by
    intro y hy;by_contra hn
    have h:y.val∈c.val\U:=⟨y.property,hn⟩
    rw [ex] at h
    exact h.elim (fun e=>hy (Or.inl (inA true e))) (fun e=>hy (Or.inr (inA false e)))
  obtain ⟨O,op,mo,clo⟩:=normal_exists_closure_subset mc (ou.preimage continuous_subtype_val) mat
  have mw:M₁⊆G O:=by
    intro x xm s
    apply mo
    intro hx
    exact hx.elim (fun h=>xm (Or.inl ((ai true s x).mp h))) (fun h=>xm (Or.inr ((ai false s x).mp h)))
  refine ⟨F,fun s y=>rfl,A,G O,fun i=>⟨aopen i,inA i,inside i,isClosed_closure.isCompact,ai i⟩,?_,(kern O op).1,isClosed_closure.isCompact,(closure_mono (kern O op).2.1).trans clo,(kern O op).2.2,?_⟩
  · exact Set.disjoint_left.mpr (fun _ h h'=>Set.disjoint_left.mp dis (inside true h) (inside false h'))
  · intro x _
    by_cases h:x∈A true
    · exact Or.inl h
    by_cases j:x∈A false
    · exact Or.inr (Or.inl j)
    exact Or.inr (Or.inr (mw (fun m=>m.elim h j)))
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_two_missing_sets_of_a_partly_attained_original_component_have_a_disjoint_open_refinement_preserving_every_true_time_and_a_compactly_contained_wholly_material_middle
