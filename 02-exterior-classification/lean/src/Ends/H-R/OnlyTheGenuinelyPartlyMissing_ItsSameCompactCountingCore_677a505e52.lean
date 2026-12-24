import C30RSeatEndsTheWhollyAttainedPhysicalComponentProducesOneIdenticalMarkedReferenceAndItsEntireInjectiveOldSectionSourceBeforeAnyAngularPeriodOrSingleSheetAssumptionR4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- Pure components and fully attained components are no longer inputs.
Keep the stronger, named exponential packet on every wholly attained original
component. Only a component with BOTH an actual double cut mark and an
unreached origin can be passed to the remaining mixed construction.  All
positive shelves and the compact remainder use this very same chosen roster. -/
theorem the_true_degree_section_only_needs_the_remaining_partly_missing_mixed_components_to_complete_its_one_native_reference_roster_with_the_very_same_material_exponential_and_genuine_compact_counting_core
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(x:SpaceModel)(xR:H.R<‖x‖):
    let E:=edgeOf R.sectionSet;let X:=H.originalPhysicalSeparatedDoubleSurface
    ∃(P:ℝ→E→E)(k:E→Bool×(M×SpaceTimeModel))(U:Set E)(b:U→X),
      H.IntrinsicMixedFiniteSectionMark E k ∧ IsOpen U ∧ IsOpenEmbedding b ∧
      (∀y:E,y.val.point∈H.HplusClosed∩H.HminusClosed→y∈U) ∧
      (∀s y,P s y∈U↔y∈U) ∧
      (∀y:U,∀o:X,H.OriginalSignedCutRayOrigin (k y.val).1 (k y.val).2 o.val↔o=b y) ∧
      ∀A:(m:X)→H.ActualDoubleAxisMark m.val,
        (∀c:edgeComponents R.sectionSet,(∃l∈c.val,l.val.point∈H.HplusClosed∩H.HminusClosed)→
          (c.val\U).Nonempty→Nonempty (PhysicalReferenceForOneOriginalMark R c))→
        ∃D:∀c:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R c,
          (∀c:edgeComponents R.sectionSet,c.val⊆U→∃φ:↥c.val→X,IsOpenEmbedding φ ∧ IsCompact (range φ) ∧ IsConnected (range φ) ∧
            (∀y:↥c.val,∀o:X,H.OriginalSignedCutRayOrigin (k y.val).1 (k y.val).2 o.val↔o=φ y) ∧
            OriginalAttainedMarkedPhysicalCountingSource R c φ A (D c)) ∧
    ∀r:edgeComponents R.sectionSet→ℝ,(∀c,0<r c)→∀T:Set (OrbitSpace H.flow H.outside),IsCompact T→
      let P:=fun c:edgeComponents R.sectionSet=>(D c).g '' {z|z.1.val<r c ∧ z.1.val<(D c).use}
      let remote:=(Subtype.val:H.outside→M) ⁻¹' endTail H.selectedEnd.ι R.R
      ∃K:Set (OrbitSpace H.flow H.outside),IsCompact K ∧ T⊆K ∧
        (H.actualOrbitProjection '' (R.sectionSet \ (remote ∪ ⋃c,P c)))⊆K ∧
        ∀p∈R.sectionSet,H.actualOrbitProjection p∉K→p∈remote ∨ ∃c,p∈P c:=by
  classical
  intro E X
  obtain ⟨P,k,U,b,mark,uo,ub,db,inv,reg,mat⟩:=
    the_original_wholly_attained_component_yields_a_single_counting_packet_whose_reference_and_injective_closed_recut_are_the_same_two_normal_physical_exponential_with_all_true_selected_side_labels R x xR
  refine ⟨P,k,U,b,mark,uo,ub,db,inv,reg,?_⟩
  intro A missing
  have atComponent(c:edgeComponents R.sectionSet):∃D:PhysicalReferenceForOneOriginalMark R c,
      c.val⊆U→∃φ:↥c.val→X,IsOpenEmbedding φ ∧ IsCompact (range φ) ∧ IsConnected (range φ) ∧
        (∀y:↥c.val,∀o:X,H.OriginalSignedCutRayOrigin (k y.val).1 (k y.val).2 o.val↔o=φ y) ∧
        OriginalAttainedMarkedPhysicalCountingSource R c φ A D:=by
    by_cases full:c.val⊆U
    · obtain ⟨φ,op,cp,cn,orig,_,arms⟩:=mat c full
      obtain ⟨D,hD⟩:=arms A
      exact ⟨D,fun _=>⟨φ,op,cp,cn,orig,hD⟩⟩
    · have rem:(c.val\U).Nonempty:=by
        by_contra h
        exact full (fun y hy=>by by_contra notIn;exact h ⟨y,hy,notIn⟩)
      have existing:Nonempty (PhysicalReferenceForOneOriginalMark R c):=by
        rcases every_physical_component_is_one_ordinary_sign_or_has_an_actual_double_label R c with double|⟨sg,ord⟩
        · exact missing c double rem
        · exact the_actual_degree_section_supplies_each_pure_packet_for_counting_its_native_reference_branches_in_the_same_orbit_space R c sg ord
      exact ⟨Classical.choice existing,fun impossible=>(full impossible).elim⟩
  let D:=fun c:edgeComponents R.sectionSet=>Classical.choose (atComponent c)
  refine ⟨D,fun c=>Classical.choose_spec (atComponent c),?_⟩
  intro r rp T ct P remote
  have cover(l:edgeOf R.sectionSet):∀ᶠ k:ActualS1OriginalLabel H in 𝓝 l.val,∀p:H.outside,k.point=p.val→p∈R.sectionSet→∃c,p∈P c:=by
    let c:edgeComponents R.sectionSet:=⟨connectedComponent l,l,rfl⟩
    let y:↥c.val:=⟨l,mem_connectedComponent⟩
    filter_upwards [(D c).labelCoverage y (r c) (rp c)] with k cs
    intro p q ps
    obtain ⟨z,zr,zt,zp⟩:=cs p q ps
    exact ⟨c,z,⟨zr,zt⟩,zp⟩
  exact (the_true_separated_compact_remainder_of_the_one_original_section_and_local_positive_source_coverage_of_its_marks_produce_a_genuine_quotient_compact_core_for_counting R P cover T ct).2.2
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_degree_section_only_needs_the_remaining_partly_missing_mixed_components_to_complete_its_one_native_reference_roster_with_the_very_same_material_exponential_and_genuine_compact_counting_core
