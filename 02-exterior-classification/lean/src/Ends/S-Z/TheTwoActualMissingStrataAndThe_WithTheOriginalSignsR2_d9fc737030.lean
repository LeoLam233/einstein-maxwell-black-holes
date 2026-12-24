import C30RSeatEndsTheOriginalMarkedSectionItselfProducesTheRealCommonPeriodAndBothPeriodicPhysicalOpenGaussianSourcesAtEveryMissingBifurcationOriginR4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]


/-- C30R §5, lines 2306–2316. All closures below are taken in the very same
connected component of the true finite edge.  The middle band retains the
real attained-origin labels in U, and its compact closure stays inside U.
The two outside bands have disjoint closures in their original sign charts. -/
theorem the_missing_extremities_of_the_actual_R20_component_leave_a_compact_attained_middle_band_and_admit_disjoint_closure_shrinks_inside_the_two_original_material_rooms
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    (c:edgeComponents R.sectionSet)(U:Set (edgeOf R.sectionSet))(ou:IsOpen U)
    (K V:Bool→Set (edgeOf R.sectionSet))(cover:c.val\U=K true∪K false)
    (dis:Disjoint (V true) (V false))(kc:∀i,IsCompact (K i))
    (kv:∀i,K i⊆V i)(vo:∀i,IsOpen (V i)):
    let C:=c.val;let E:=edgeOf R.sectionSet
    let val:↥C→E:=Subtype.val
    ∃A:Bool→Set ↥C,∃W M₀:Set ↥C,
        (∀i,IsOpen (A i) ∧ val ⁻¹' K i⊆A i ∧ closure (A i)⊆val ⁻¹' V i ∧ IsCompact (closure (A i))) ∧
        Disjoint (closure (A true)) (closure (A false)) ∧
        M₀=(A true∪A false)ᶜ ∧ IsCompact M₀ ∧ IsOpen W ∧ M₀⊆W ∧ closure W⊆val ⁻¹' U ∧
        IsCompact (closure W) ∧ (univ:Set ↥C)⊆A true∪(A false∪W):=by
  classical
  intro C E v
  letI :T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  obtain ⟨l,cl⟩:=c.property
  have cK:IsCompact C:=by
    change IsCompact c.val
    rw [←cl]
    exact ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l).2.1
  letI :CompactSpace ↥C:=isCompact_iff_compactSpace.mp cK
  have vc:Continuous v:=continuous_subtype_val
  have sides(i:Bool):∃D:Set ↥C,IsOpen D ∧ v ⁻¹' K i⊆D ∧ closure D⊆v ⁻¹' V i:=
    normal_exists_closure_subset ((kc i).isClosed.preimage vc) ((vo i).preimage vc) (preimage_mono (kv i))
  choose A op middle nesting using sides
  have disA:Disjoint (closure (A true)) (closure (A false)):=by
    apply Set.disjoint_left.mpr
    intro y hp hm
    exact Set.disjoint_left.mp dis ((nesting true) hp) ((nesting false) hm)
  let M₀:Set ↥C:=(A true∪A false)ᶜ
  have mc:IsClosed M₀:=((op true).union (op false)).isClosed_compl
  have actual:M₀⊆v ⁻¹' U:=by
    intro y hy
    by_contra outside
    have missing:y.val∈c.val\U:=⟨y.property,outside⟩
    rw [cover] at missing
    rcases missing with h|h
    · exact hy (Or.inl (middle true h))
    · exact hy (Or.inr (middle false h))
  obtain ⟨W,ow,sw,closed⟩:=normal_exists_closure_subset mc (ou.preimage vc) actual
  refine ⟨A,W,M₀,fun i=>⟨op i,middle i,nesting i,isClosed_closure.isCompact⟩,disA,rfl,mc.isCompact,ow,sw,closed,isClosed_closure.isCompact,?_⟩
  intro y _
  by_cases a:y∈A true
  · exact Or.inl a
  by_cases b:y∈A false
  · exact Or.inr (Or.inl b)
  exact Or.inr (Or.inr (sw (fun h=>h.elim a b)))
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_missing_extremities_of_the_actual_R20_component_leave_a_compact_attained_middle_band_and_admit_disjoint_closure_shrinks_inside_the_two_original_material_rooms
