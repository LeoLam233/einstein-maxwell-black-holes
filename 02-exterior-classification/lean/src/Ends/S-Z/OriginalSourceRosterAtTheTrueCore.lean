import C30RSeatEndsActualPurePhysicalReference
import C30RSeatEndsActualCompactSourceRemainder
import C30RSeatEndsActualComponentCases
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
/-- One marked source packet for branch counting. The reference b belongs
to Q and need not yet be injective. The source map g belongs to the actual
section, and covers a full ONE-SIDED original label germ even after
arbitrary radial restriction. -/
structure PhysicalReferenceForOneOriginalMark {H:ClassificationInput (M:=M) (S:=S)}
    (R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet) where
  a:ℝ
  use:ℝ
  positive:0<use
  bound:use≤a
  P:StationaryFlow ↥c.val
  h:ℝ×↥c.val→ℝ
  g:↥(Ioo (0:ℝ) a)×↥c.val→H.outside
  b:↥(Ioo (0:ℝ) a)×↥c.val→OrbitSpace H.flow H.outside
  present:∀z,z.1.val<use→g z∈R.sectionSet ∧ H.actualOrbitProjection (g z)=b (z.1,P.eval (-(h (z.1.val,z.2))) z.2)
  labelCoverage:∀y:↥c.val,∀v>0,∀ᶠ k:ActualS1OriginalLabel H in 𝓝 y.val.val,
    ∀p:H.outside,k.point=p.val→p∈R.sectionSet→∃z,z.1.val<v ∧ z.1.val<use ∧ g z=p
  continuous:Continuous b
  native:∀x,∃e:OpenPartialHomeomorph (↥(Ioo (0:ℝ) a)×↥c.val) (OrbitSpace H.flow H.outside),x∈e.source ∧ b x∈e.target ∧ ∀u,e u=b u
  escape:∀K:Set (OrbitSpace H.flow H.outside),IsCompact K→∃t∈Ioo (0:ℝ) use,∀r:↥(Ioo (0:ℝ) a),r.val<t→∀y,b (r,y)∉K
  shelf:∀r:↥(Ioo (0:ℝ) a),r.val<use→∀K:Set (OrbitSpace H.flow H.outside),IsCompact K→(∀y,b (r,y)∉K)→
    IsCompact (fun z : ℝ × ↥c.val => ∃ x : ↥(Ioo (0:ℝ) a), z.1=x.val ∧ x.val<r.val ∧ b (x,z.2)∈K)

/-- Produce the whole physical packet, including separated source-side
exhaustion, directly from the original physics on each pure component. -/
theorem the_actual_degree_section_supplies_each_pure_packet_for_counting_its_native_reference_branches_in_the_same_orbit_space
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (c:edgeComponents R.sectionSet)(up:Bool)(ordinary:∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus)):
    Nonempty (PhysicalReferenceForOneOriginalMark R c):=by
  classical
  obtain ⟨ch,P,u,V,N,_,_,_,_,_,_,ε,ep,j,h,_,_,_,_,a,ap,ae,t,ht,near,_,cont,inv,cross,esc,shelf⟩:=
    each_ordinary_finite_component_of_the_genuine_original_signed_section_produces_its_own_entered_reference_in_the_real_orbit_space_with_all_local_branches_uniform_escape_and_actual_compact_inverse_shelves R c up ordinary
  let X:=↥(Ioo (0:ℝ) a)×↥c.val
  let get:=fun r:↥(Ioo (0:ℝ) a)=>(⟨r.val,r.property.1,r.property.2.trans_le ae⟩:Ioo (0:ℝ) ε)
  let f:=fun z:X=>j (get z.1) (h (z.1.val,z.2),z.2)
  let b:=fun z:X=>H.actualOrbitProjection (j (get z.1) (0,z.2))
  refine ⟨⟨a,t,ht.1,ht.2,P,h,f,b,fun z hz=>cross z.1 hz z.2,?_,cont,inv,esc,shelf⟩⟩
  intro y v vp
  have atP:Tendsto (OriginalExteriorSideGerm.point:ActualS1OriginalLabel H→M) (𝓝 y.val.val) (𝓝 y.val.val.point):=OriginalExteriorSideGerm.point_continuous.continuousAt
  filter_upwards [atP.eventually (near y univ univ_mem v vp)] with k served
  intro p q ps
  obtain ⟨r,rv,rt,z,_,here⟩:=served (q.symm ▸ p.property) (by simpa only [q] using ps)
  exact ⟨(r,z),rv,rt,Subtype.ext (here.trans q)⟩

/-- For a finite marked edge roster on the actual R20 section, ordinary
components are now generated internally. Only components actually meeting
the double stratum need mixed packets. For EVERY independent choice of
smaller source cut and genuine compact comparison rims, the projected
closed separated remainder is a compact set in the one original quotient.
Outside it every original section point is consumed by its own true
source or by the marked exterior end. -/
theorem mixed_reference_packets_only_on_components_that_actually_meet_the_two_horizons_complete_the_whole_original_degree_section_roster_and_its_real_compact_counting_core
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (mixed:∀c:edgeComponents R.sectionSet,(∃l∈c.val,l.val.point∈H.HplusClosed∩H.HminusClosed)→Nonempty (PhysicalReferenceForOneOriginalMark R c)):
    ∃A:∀c:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R c,
    ∀r:edgeComponents R.sectionSet→ℝ,(∀c,0<r c)→∀T:Set (OrbitSpace H.flow H.outside),IsCompact T→
      let P:=fun c:edgeComponents R.sectionSet=>(A c).g '' {z|z.1.val<r c ∧ z.1.val<(A c).use}
      let remote:=(Subtype.val:H.outside→M) ⁻¹' endTail H.selectedEnd.ι R.R
      ∃K:Set (OrbitSpace H.flow H.outside),IsCompact K ∧ T⊆K ∧
        (H.actualOrbitProjection '' (R.sectionSet \ (remote ∪ ⋃c,P c)))⊆K ∧
        ∀p∈R.sectionSet,H.actualOrbitProjection p∉K→p∈remote ∨ ∃c,p∈P c:=by
  classical
  have existsA(c:edgeComponents R.sectionSet):Nonempty (PhysicalReferenceForOneOriginalMark R c):=by
    rcases every_physical_component_is_one_ordinary_sign_or_has_an_actual_double_label R c with dbl|⟨s,word⟩
    · exact mixed c dbl
    · exact the_actual_degree_section_supplies_each_pure_packet_for_counting_its_native_reference_branches_in_the_same_orbit_space R c s word
  let A:=fun c=>Classical.choice (existsA c)
  refine ⟨A,?_⟩
  intro r rp T ct P remote
  have cover(l:edgeOf R.sectionSet):∀ᶠ k:ActualS1OriginalLabel H in 𝓝 l.val,∀p:H.outside,k.point=p.val→p∈R.sectionSet→∃c,p∈P c:=by
    let c:edgeComponents R.sectionSet:=⟨connectedComponent l,l,rfl⟩
    let y:↥c.val:=⟨l,mem_connectedComponent⟩
    filter_upwards [(A c).labelCoverage y (r c) (rp c)] with k cs
    intro p q ps
    obtain ⟨z,zr,zt,zp⟩:=cs p q ps
    exact ⟨c,z,⟨zr,zt⟩,zp⟩
  exact (the_true_separated_compact_remainder_of_the_one_original_section_and_local_positive_source_coverage_of_its_marks_produce_a_genuine_quotient_compact_core_for_counting R P cover T ct).2.2
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_degree_section_supplies_each_pure_packet_for_counting_its_native_reference_branches_in_the_same_orbit_space
#print axioms EMClassification.C30RSeatEnds.mixed_reference_packets_only_on_components_that_actually_meet_the_two_horizons_complete_the_whole_original_degree_section_roster_and_its_real_compact_counting_core
