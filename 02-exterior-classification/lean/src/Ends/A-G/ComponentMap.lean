import C30RSeatEndsSeparateInfinity
open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

def edgeComponents {H:ClassificationInput (M:=M) (S:=S)} (G:Set H.outside) :=
  range (fun l:edgeOf G=>connectedComponent l)

/-- Every original compact connected finite-edge component determines
one actual nondistinguished end, independently of its representative.
This map is onto: no genuine end is lost, and no AF end is counted as
finite.  No injectivity or unproved geometric collar is built in. -/
theorem finite_components_map_onto_all_actual_inner_ends
    {H:ClassificationInput (M:=M) (S:=S)}
    (R:OriginalC30RSignedDegreeSection H)
    (onto:Surjective (fun p:R.sectionSet=>H.actualOrbitProjection p.val))
    (d:TopologicalEnd (OrbitSpace H.flow H.outside))
    (isAF:IsDistinguishedOrbitEnd H.flow H.outside H.selectedEnd.ι d):
    ∃ f:edgeComponents R.sectionSet → InnerEnds H.flow H.outside d,
      Surjective f ∧ ∀ c (l:edgeOf R.sectionSet),l∈c.val →
        ∀ K,l.val∈limitsOver R.sectionSet ((f c).val.side K) := by
  classical
  let E := edgeOf R.sectionSet
  let C := edgeComponents R.sectionSet
  let I := InnerEnds H.flow H.outside d
  have spec (l:E) := each_finite_label_reads_exactly_one_orbit_end R l
  let eOf := fun l:E=>(spec l).choose
  have read (l:E) (K) : l.val∈limitsOver R.sectionSet ((eOf l).side K) := (spec l).choose_spec.1 K
  obtain ⟨B,never⟩ := no_finite_physical_label_reads_the_distinguished_end R d isAF
  have nd(l:E) : eOf l≠d := by intro h;exact never l (h ▸ read l B)
  let mark := fun c:C=>c.property.choose
  have repr (c:C) : connectedComponent (mark c)=c.val := c.property.choose_spec
  let f := fun c:C=>(⟨eOf (mark c),nd (mark c)⟩:I)
  have valid (c:C)(l:E)(inC:l∈c.val)(K):l.val∈limitsOver R.sectionSet ((f c).val.side K) := by
    have within : l∈connectedComponent (mark c) := (repr c).symm ▸ inC
    exact (trace_is_clopen_on_separated_edge R (eOf (mark c)) K).connectedComponent_subset (read (mark c) K) within
  refine ⟨f,?_,valid⟩
  intro e
  obtain ⟨l,inS,out,he⟩ := end_has_physical_trace_on_the_same_edge R onto d e.val isAF e.property
  let x : E := ⟨l,inS,out⟩
  let c : C := ⟨connectedComponent x,x,rfl⟩
  exact ⟨c,Subtype.ext (end_unique_at_label R x (f c).val e.val (valid c x mem_connectedComponent) he)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.finite_components_map_onto_all_actual_inner_ends
