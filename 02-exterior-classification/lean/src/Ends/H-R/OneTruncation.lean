import C30RSeatEndsComponentMap
open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

private theorem one_compact_distinguishes_a_finite_complete_Freudenthal_family
    {Q:Type*} [TopologicalSpace Q] [Finite (TopologicalEnd Q)] :
    ∃K:Comp Q,∀L:Comp Q,K.val⊆L.val→∀a b:TopologicalEnd Q,
       a≠b→¬(a.side L∩b.side L).Nonempty :=by
  classical
  have sep(a b:TopologicalEnd Q):∃K:Comp Q,a≠b→¬(a.side K∩b.side K).Nonempty:=by
    by_cases h:a=b
    · exact ⟨⟨∅,isCompact_empty⟩,fun n=>(n h).elim⟩
    · by_contra! every
      exact h (actualTopologicalEnd_eq_of_commonSides a b fun k=>(every k).2)
  choose B hB using sep
  let K:Comp Q:=⟨⋃a,⋃b,(B a b).val,isCompact_iUnion (fun a=>isCompact_iUnion (fun b=>(B a b).property))⟩
  have ins(a b:TopologicalEnd Q):(B a b).val⊆K.val:=fun _ hx=>mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨b,hx⟩⟩
  refine ⟨K,?_⟩
  intro L larger a b dif meet
  obtain ⟨x,xa,xb⟩:=meet
  have sub:= (ins a b).trans larger
  exact hB a b dif ⟨x,a.compatible _ _ sub xa,b.compatible _ _ sub xb⟩

private theorem original_label_reading_two_sides_of_the_same_cut_detects_an_actual_common_quotient_point
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    (l:edgeOf R.sectionSet)(K:Comp (OrbitSpace H.flow H.outside))
    (a b:TopologicalEnd (OrbitSpace H.flow H.outside))
    (first:l.val∈limitsOver R.sectionSet (a.side K))(second:l.val∈limitsOver R.sectionSet (b.side K)):
    (a.side K ∩ b.side K).Nonempty:=by
  obtain ⟨W,wo,lw,wconn,avoid⟩:=window_avoids_compact R l K
  let U:=projectionRoom R.sectionSet W
  have meets(e:TopologicalEnd (OrbitSpace H.flow H.outside))(close:l.val∈limitsOver R.sectionSet (e.side K)):
      (U∩e.side K).Nonempty:=by
    obtain ⟨u,uw,z,⟨zs,side⟩,point⟩:=mem_closure_iff.mp close W wo lw
    exact ⟨H.actualOrbitProjection z,⟨z,⟨zs,⟨u,uw,point.symm⟩⟩,rfl⟩,side⟩
  obtain ⟨x,xu,xa⟩:=meets a first
  obtain ⟨y,yu,yb⟩:=meets b second
  obtain ⟨p,pk,eq⟩:=a.component K
  rw [eq] at xa ⊢
  have back:connectedComponentIn K.valᶜ x⊆connectedComponentIn K.valᶜ p:=by
    have toX:connectedComponentIn K.valᶜ p⊆connectedComponentIn K.valᶜ x:=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn xa (connectedComponentIn_subset _ _)
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (toX (mem_connectedComponentIn pk)) (connectedComponentIn_subset _ _)
  exact ⟨y,back (wconn.subset_connectedComponentIn xu avoid yu),yb⟩

/-- Beyond a single true compact truncation, one physical edge label and
a single reading at *any* larger compact identify its exact Freudenthal end,
not just the limit over all compacts. All genuine ends are separated in this
same test, including the exterior end. Distinct components over one end are
not identified by fiat. -/
theorem one_actual_compact_truncation_identifies_all_real_end_fibers_of_the_same_physical_section
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    (onto:Surjective (fun p:R.sectionSet=>H.actualOrbitProjection p.val))
    (d:TopologicalEnd (OrbitSpace H.flow H.outside))
    (isAF:IsDistinguishedOrbitEnd H.flow H.outside H.selectedEnd.ι d):
    let Q:=OrbitSpace H.flow H.outside
    ∃ (f:edgeComponents R.sectionSet→InnerEnds H.flow H.outside d) (K:Comp Q),
      Surjective f ∧ ∀L:Comp Q,K.val⊆L.val→
        (∀a b:TopologicalEnd Q,a≠b→¬(a.side L∩b.side L).Nonempty) ∧
        ∀c (l:edgeOf R.sectionSet),l∈c.val→∀e:TopologicalEnd Q,
          l.val∈limitsOver R.sectionSet (e.side L) ↔ e=(f c).val:=by
  classical
  intro Q
  let I:=InnerEnds H.flow H.outside d
  let _ :Finite I:=finite_number_of_inner_ends R onto d isAF
  let get:Option I→TopologicalEnd Q:=fun x=>x.elim d Subtype.val
  have go:Surjective get:=by
    intro e
    by_cases h:e=d
    · exact ⟨none,h.symm⟩
    · exact ⟨some ⟨e,h⟩,rfl⟩
  let _ :Finite (TopologicalEnd Q):=Finite.of_surjective get go
  obtain ⟨K,identify⟩:=one_compact_distinguishes_a_finite_complete_Freudenthal_family (Q:=Q)
  obtain ⟨f,sur,read⟩:=finite_components_map_onto_all_actual_inner_ends R onto d isAF
  refine ⟨f,K,sur,?_⟩
  intro L leK
  refine ⟨identify L leK,?_⟩
  intro c l inC e
  constructor
  · intro hit
    by_contra dif
    exact identify L leK e (f c).val dif (original_label_reading_two_sides_of_the_same_cut_detects_an_actual_common_quotient_point R l L e _ hit (read c l inC L))
  · rintro rfl
    exact read c l inC L
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_actual_compact_truncation_identifies_all_real_end_fibers_of_the_same_physical_section
