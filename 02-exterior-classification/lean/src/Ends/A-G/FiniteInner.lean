import C30RSeatEndsConnectedWindows
import TOD6_OTHER_END_ACTUAL_C30R_THE_NATIVE_MIXED_FINITE_EDGE_OF_THE_ORIGINAL_DISTINGUISHED_SECTION_HAS_FINITELY_MANY_COMPACT_OPEN_CONNECTED_LABEL_COMPONENTS_WITHOUT_IDENTIFYING_COINCIDENT_PHYSICAL_EVENTS_R3
open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
namespace C30RSeatEnds
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

abbrev Comp (Q:Type*) [TopologicalSpace Q] := {s:Set Q // IsCompact s}
def limitsOver {H:ClassificationInput (M:=M) (S:=S)} (G:Set H.outside)
    (D:Set (OrbitSpace H.flow H.outside)) : Set (ActualS1OriginalLabel H) :=
  closure (actualS1OriginalInteriorLabels H (G∩(H.actualOrbitProjection ⁻¹' D)))

private theorem comp_contains_connected {Q:Type*} [TopologicalSpace Q] (e:TopologicalEnd Q)
    (K:Comp Q) (U:Set Q) (uc:IsPreconnected U) (ua:U⊆K.valᶜ)
    (non:(U∩e.side K).Nonempty) : U⊆e.side K := by
  obtain ⟨q,u,hq⟩ := non
  obtain ⟨p,kp,eq⟩ := e.component K
  rw [eq] at hq ⊢
  have h₁ : connectedComponentIn K.valᶜ p ⊆ connectedComponentIn K.valᶜ q :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn hq (connectedComponentIn_subset _ _)
  have h₂ : connectedComponentIn K.valᶜ q ⊆ connectedComponentIn K.valᶜ p :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn (h₁ (mem_connectedComponentIn kp)) (connectedComponentIn_subset _ _)
  exact (uc.subset_connectedComponentIn u ua).trans h₂

theorem window_avoids_compact {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    (l:edgeOf R.sectionSet) (K:Comp (OrbitSpace H.flow H.outside)):
    ∃W:Set (ActualS1OriginalLabel H),IsOpen W ∧ l.val∈W ∧
      IsPreconnected (projectionRoom R.sectionSet W) ∧ projectionRoom R.sectionSet W ⊆ K.valᶜ := by
  let π := fun p:R.sectionSet=>H.actualOrbitProjection p.val
  let phys := fun p:R.sectionSet=>p.val.val
  let F := phys '' (π ⁻¹' K.val)
  have fc : IsCompact F := (R.proper.isCompact_preimage K.property).image (continuous_subtype_val.comp continuous_subtype_val)
  let N:Set (ActualS1OriginalLabel H) := OriginalExteriorSideGerm.point ⁻¹' Fᶜ
  have no : IsOpen N := fc.isClosed.isOpen_compl.preimage OriginalExteriorSideGerm.point_continuous
  have off : l.val∈N := by
    rintro ⟨a,_,ha⟩
    exact l.property.2 (ha ▸ a.val.property)
  obtain ⟨W,wo,lw,sub,pc⟩ := connected_projected_rooms_on_the_true_edge R l N no off
  refine ⟨W,wo,lw,pc,?_⟩
  rintro q ⟨z,⟨zg,⟨a,aw,ap⟩⟩,rfl⟩ k
  have n : a.point∉F := sub aw
  exact n ⟨⟨z,zg⟩,k,ap.symm⟩

private theorem room_meets_trace {H:ClassificationInput (M:=M) (S:=S)}
    {G:Set H.outside} {D:Set (OrbitSpace H.flow H.outside)} {l:ActualS1OriginalLabel H}
    (h:l∈limitsOver G D) {W:Set (ActualS1OriginalLabel H)} (wo:IsOpen W) (lw:l∈W):
    (projectionRoom G W ∩ D).Nonempty := by
  obtain ⟨b,bw,z,⟨zg,zd⟩,zb⟩ := mem_closure_iff.mp h W wo lw
  exact ⟨H.actualOrbitProjection z,⟨z,⟨zg,⟨b,bw,zb.symm⟩⟩,rfl⟩,zd⟩

/-- At any finite edge point, properness removes the inverse image of a
fixed compact before the true connected half-room is chosen. Hence the
edge labels that see a specified compact-complement component form a clopen
subset, including at a double point with two distinct physical sheets. -/
theorem trace_is_clopen_on_separated_edge {H:ClassificationInput (M:=M) (S:=S)}
    (R:OriginalC30RSignedDegreeSection H) (e:TopologicalEnd (OrbitSpace H.flow H.outside))
    (K:Comp (OrbitSpace H.flow H.outside)):
    IsClopen ((Subtype.val : edgeOf R.sectionSet → ActualS1OriginalLabel H) ⁻¹'
      limitsOver R.sectionSet (e.side K)) := by
  classical
  refine ⟨isClosed_closure.preimage continuous_subtype_val,?_⟩
  apply isOpen_iff_mem_nhds.mpr
  intro l hl
  obtain ⟨W,wo,lw,pc,avoid⟩ := window_avoids_compact R l K
  have inside := comp_contains_connected e K _ pc avoid (room_meets_trace hl wo lw)
  apply Filter.mem_of_superset ((wo.preimage continuous_subtype_val).mem_nhds lw)
  intro x xw
  apply _root_.mem_closure_iff.mpr
  intro O oo xo
  obtain ⟨a,⟨aO,aW⟩,z,zg,za⟩ := mem_closure_iff.mp x.property.1 (O∩W) (oo.inter wo) ⟨xo,xw⟩
  have qW : H.actualOrbitProjection z ∈ projectionRoom R.sectionSet W :=
    ⟨z,⟨zg,⟨a,aW,za.symm⟩⟩,rfl⟩
  exact ⟨a,aO,⟨z,⟨zg,inside qW⟩,za⟩⟩

/-- The same separated edge label cannot see two inequivalent inverse
systems of compact-complement components. -/
theorem end_unique_at_label {H:ClassificationInput (M:=M) (S:=S)}
    (R:OriginalC30RSignedDegreeSection H) (l:edgeOf R.sectionSet)
    (e f:TopologicalEnd (OrbitSpace H.flow H.outside))
    (he:∀K,l.val∈limitsOver R.sectionSet (e.side K))
    (hf:∀K,l.val∈limitsOver R.sectionSet (f.side K)) : e=f := by
  apply actualTopologicalEnd_eq_of_commonSides
  intro K
  obtain ⟨W,wo,lw,pc,avoid⟩ := window_avoids_compact R l K
  have sub := comp_contains_connected e K _ pc avoid (room_meets_trace (he K) wo lw)
  obtain ⟨q,qW,qf⟩ := room_meets_trace (hf K) wo lw
  exact ⟨q, sub qW,qf⟩

/-- Proper degree-one coverage and the actual finite connected half-rooms
bound the total number of nondistinguished ends by the number of edge
components. No construction of embedded stationary collars is presumed. -/
theorem finite_number_of_inner_ends {H:ClassificationInput (M:=M) (S:=S)}
    (R:OriginalC30RSignedDegreeSection H)
    (onto:Surjective (fun p:R.sectionSet=>H.actualOrbitProjection p.val))
    (d:TopologicalEnd (OrbitSpace H.flow H.outside))
    (isAF:IsDistinguishedOrbitEnd H.flow H.outside H.selectedEnd.ι d):
    Finite (InnerEnds H.flow H.outside d) := by
  classical
  let E := edgeOf R.sectionSet
  let Q := OrbitSpace H.flow H.outside
  let I := InnerEnds H.flow H.outside d
  have assign (e:I) : ∃ l:E,∀K,l.val∈limitsOver R.sectionSet (e.val.side K) := by
    obtain ⟨l,inS,ed,reads⟩ := end_has_physical_trace_on_the_same_edge R onto d e.val isAF e.property
    exact ⟨⟨l,inS,ed⟩,reads⟩
  choose mark markRead using assign
  let comps := range (fun l:E => connectedComponent l)
  have hc : comps.Finite := (H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).1
  let _ : Finite comps := hc
  let code (e:I) : comps := ⟨connectedComponent (mark e), mark e,rfl⟩
  apply Finite.of_injective code
  intro e f eq
  apply Subtype.ext
  have ce : connectedComponent (mark e) = connectedComponent (mark f) := congrArg Subtype.val eq
  have target : mark f ∈ connectedComponent (mark e) := ce.symm ▸ mem_connectedComponent
  apply end_unique_at_label R (mark f) e.val f.val _ (markRead f)
  intro K
  have openclosed := trace_is_clopen_on_separated_edge R e.val K
  exact openclosed.connectedComponent_subset (markRead e K) target

end
end C30RSeatEnds
end EMClassification
#print axioms EMClassification.C30RSeatEnds.finite_number_of_inner_ends
