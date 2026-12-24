import C30RSeatEndsAngularPhysicalRoot
open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- No ordinary sign is assumed even for a single original compact edge
component.  A component avoiding the two-face locus lies on one and the
same open ordinary horizon, with the time reversal handled explicitly. -/
theorem every_physical_component_is_one_ordinary_sign_or_has_an_actual_double_label
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    (c:edgeComponents R.sectionSet):
    (∃l∈c.val,l.val.point∈H.HplusClosed∩H.HminusClosed) ∨
    ∃upper:Bool,∀l∈c.val,l.val.point∈(if upper then H.Hplus else H.Hminus) := by
  classical
  let E:=edgeOf R.sectionSet
  let q:=fun l:E=>l.val.point
  let B:=chronoPast H.g H.timeDirection H.saturatedEnd
  let F:=chronoFuture H.g H.timeDirection H.saturatedEnd
  have qc:Continuous q:=OriginalExteriorSideGerm.point_continuous.comp continuous_subtype_val
  have cb (l:E):q l∈closure B := closure_mono (show H.outside⊆B from fun _ h=>h.1)
    (original_actual_side_germ_base_point_in_exterior_closure H.outside l.val)
  have cf (l:E):q l∈closure F := closure_mono (show H.outside⊆F from fun _ h=>h.2)
    (original_actual_side_germ_base_point_in_exterior_closure H.outside l.val)
  have boundary (l:E):q l∈H.HplusClosed∪H.HminusClosed := by
    by_cases z:q l∈B
    · exact Or.inr ⟨cf l,fun i=>l.property.2 ⟨z,interior_subset i⟩⟩
    · exact Or.inl ⟨cb l,fun i=>z (interior_subset i)⟩
  let U := (q ⁻¹' H.HminusClosed)ᶜ
  let V := (q ⁻¹' H.HplusClosed)ᶜ
  have uo:IsOpen U:=((isClosed_frontier:IsClosed H.HminusClosed).preimage qc).isOpen_compl
  have vo:IsOpen V:=((isClosed_frontier:IsClosed H.HplusClosed).preimage qc).isOpen_compl
  have dis:Disjoint U V := Set.disjoint_left.mpr (fun {l} hu hv=>(boundary l).elim hv hu)
  by_cases both:∃l∈c.val,l.val.point∈H.HplusClosed∩H.HminusClosed
  · exact Or.inl both
  right
  have cover:c.val⊆U∪V := by
    intro l lc
    by_cases z:q l∈H.HminusClosed
    · exact Or.inr (fun p=>both ⟨l,lc,p,z⟩)
    · exact Or.inl z
  obtain ⟨l,rep⟩:=c.property
  have con:IsPreconnected c.val:=rep ▸ isPreconnected_connectedComponent
  rcases con.subset_or_subset uo vo dis cover with future|past
  · refine ⟨true,?_⟩
    intro z zc
    have m:q z∉H.HminusClosed:=future zc
    have atF:q z∈F:=by by_contra no;exact m ⟨cf z,fun i=>no (interior_subset i)⟩
    exact ⟨(boundary z).resolve_right m,atF⟩
  · refine ⟨false,?_⟩
    intro z zc
    have p:q z∉H.HplusClosed:=past zc
    have atB:q z∈B:=by by_contra no;exact p ⟨cb z,fun i=>no (interior_subset i)⟩
    exact ⟨(boundary z).resolve_left p,atB⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_physical_component_is_one_ordinary_sign_or_has_an_actual_double_label
