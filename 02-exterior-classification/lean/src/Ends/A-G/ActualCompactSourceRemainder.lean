import C30RSeatEndsPhysicalOrbitUnitTest
import C30RSeatEndsBoundaryTrace
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The compact core needed to count inverse branches is produced, rather
than supplied. Remove the actual old AF end and the actual positive source
collars. Local exhaustion of all finite marks puts the *closed separated*
remainder back inside the original DOC. Project its compact closure and
adjoin the chosen compact collection of rims. In particular no complement
of closed deep tails is asserted compact. -/
theorem the_true_separated_compact_remainder_of_the_one_original_section_and_local_positive_source_coverage_of_its_marks_produce_a_genuine_quotient_compact_core_for_counting
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {I:Type*}(served:I→Set H.outside)
    (localCover:∀l:edgeOf R.sectionSet,∀ᶠ k:ActualS1OriginalLabel H in 𝓝 l.val,
      ∀p:H.outside,k.point=p.val→p∈R.sectionSet→∃i,p∈served i)
    (rim:Set (OrbitSpace H.flow H.outside))(compactRim:IsCompact rim):
    let remote:=(Subtype.val:H.outside→M) ⁻¹' endTail H.selectedEnd.ι R.R
    let core:=R.sectionSet \ (remote ∪ ⋃i,served i)
    let L:=closure (actualS1OriginalInteriorLabels H core)
    IsCompact L ∧ (∀k∈L,k.point∈H.outside) ∧
    ∃K:Set (OrbitSpace H.flow H.outside),IsCompact K ∧ rim⊆K ∧
      (H.actualOrbitProjection '' core)⊆K ∧
      ∀p∈R.sectionSet,H.actualOrbitProjection p∉K→p∈remote ∨ ∃i,p∈served i:=by
  classical
  intro remote core L
  have included:actualS1OriginalInteriorLabels H core⊆actualS1OriginalInteriorLabels H (R.sectionSet \ remote):=by
    rintro k ⟨p,hp,eq⟩
    exact ⟨p,⟨hp.1,fun z=>hp.2 (Or.inl z)⟩,eq⟩
  have Lcompact:IsCompact L:=R.compactRemainder.of_isClosed_subset isClosed_closure (closure_mono included)
  have edgeIn:actualS1OriginalInteriorLabels H core⊆actualS1OriginalInteriorLabels H R.sectionSet:=by
    rintro k ⟨p,hp,eq⟩;exact ⟨p,hp.1,eq⟩
  have inside(k:ActualS1OriginalLabel H)(hk:k∈L):k.point∈H.outside:=by
    by_contra no
    let l:edgeOf R.sectionSet:=⟨k,closure_mono edgeIn hk,no⟩
    have miss:(actualS1OriginalInteriorLabels H core)ᶜ∈𝓝 k:=by
      filter_upwards [localCover l] with w cover
      rintro ⟨v,hv,eq⟩
      have atPoint:w.point=v.val:=by rw [←eq]
      obtain ⟨i,onEnd⟩:=cover v atPoint hv.1
      exact hv.2 (Or.inr (mem_iUnion.mpr ⟨i,onEnd⟩))
    obtain ⟨w,h₁,h₂⟩:=mem_closure_iff_nhds.mp hk _ miss
    exact h₁ h₂
  letI :CompactSpace L:=isCompact_iff_compactSpace.mp Lcompact
  let read:=fun k:L=>(⟨k.val.point,inside k.val k.property⟩:H.outside)
  have co:Continuous read:=(OriginalExteriorSideGerm.point_continuous.comp continuous_subtype_val).subtype_mk _
  let K₀:=range (H.actualOrbitProjection ∘ read)
  have compact₀:IsCompact K₀:=isCompact_range (H.actualOutsideOrbitOpenProjection.continuous.comp co)
  have coreIn:H.actualOrbitProjection '' core⊆K₀:=by
    rintro x ⟨p,pc,rfl⟩
    let b:=fun (a:M)(ha:a∈H.outside)=>Classical.choice (H.original_exterior_actual_local_branch_pair_at_all_closure (subset_closure ha))
    let l:=originalActualExteriorCanonicalInterior H.outside b p
    have mem:l∈actualS1OriginalInteriorLabels H core:=⟨p,pc,rfl⟩
    let k:L:=⟨l,subset_closure mem⟩
    have same:read k=p:=Subtype.ext rfl
    exact ⟨k,congrArg H.actualOrbitProjection same⟩
  refine ⟨Lcompact,inside,K₀∪rim,compact₀.union compactRim,subset_union_right,coreIn.trans subset_union_left,?_⟩
  intro p ps outside
  by_contra missing
  have notIn:p∉remote∪⋃i,served i:=by rintro (rem|win);exact missing (Or.inl rem);exact missing (Or.inr (mem_iUnion.mp win))
  exact outside (Or.inl (coreIn ⟨p,⟨ps,notIn⟩,rfl⟩))
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_separated_compact_remainder_of_the_one_original_section_and_local_positive_source_coverage_of_its_marks_produce_a_genuine_quotient_compact_core_for_counting
