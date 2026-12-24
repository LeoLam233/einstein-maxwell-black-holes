import C30RSeatEndsTrueEscape
import C30RSeatEndsPhysicalInverseRooms
import C30RSeatEndsReferenceAnnuli
import TOD6_OTHER_END_ACTUAL_C30R_THE_NATIVE_FINITE_SECTION_AND_ITS_BALANCED_REFERENCE_HAVE_IDENTICAL_PROJECTED_RADIUS_LAYERS_BY_THE_INTERMEDIATE_VALUE_THEOREM_ON_THE_ACTUAL_MOVING_ANGLE_ORBIT_EVEN_FOR_UNBOUNDED_HEIGHT
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- A physical stationary graph on a genuine cut half collar, even if its height
diverges as r tends to zero, gives all the compact shelves used to count sheets
of its reference cut. Both cuts are related only on r>0. No compactness or
ambient zero value of the time-zero reference is imposed. -/
theorem actual_positive_section_reconstruction_alone_produces_escape_of_the_entire_stationary_reference_and_compact_local_inverse_fibres_past_every_true_working_rim
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    [T2Space (OrbitSpace H.flow H.outside)]
    {C:Type*}[TopologicalSpace C][T2Space C][CompactSpace C](r₀:ℝ)(rp:0<r₀)
    (l:C→edgeOf R.sectionSet)(J:ℝ×C→R.sectionSet)(physical:ℝ×C→M)
    (edge:∀y,physical (0,y)=(l y).val.point)
    (near:∀y,ContinuousWithinAt physical (Ici (0:ℝ) ×ˢ (univ:Set C)) (0,y))
    (honest:∀r,0<r→ r<r₀→∀y,(J (r,y)).val.val=physical (r,y))
    (P:StationaryFlow C)(pc:Continuous (fun z:ℝ×C=>P.eval z.1 z.2))
    (i:ℝ×C→H.actualOutsideOpen)(h:ℝ×C→ℝ)
    (hs:∀r∈Ioo 0 r₀,Continuous (fun y:C=>h (r,y))):
    let b:=fun z:ℝ×C=>H.actualOrbitProjection (i z)
    let A:=fun z:ℝ×C=>(z.1,P.eval (-(h z)) z.2)
    (∀r∈Ioo 0 r₀,∀y,H.actualOrbitProjection (J (r,y)).val=b (A (r,y)))→
    ContinuousOn b (Ioo 0 r₀ ×ˢ (univ:Set C))→
      (∀K:Set (OrbitSpace H.flow H.outside),IsCompact K→∃a>0,a<r₀ ∧ ∀r,0<r→ r<a→∀y,b (r,y)∉K) ∧
      ∀r∈Ioo 0 r₀,∀K:Set (OrbitSpace H.flow H.outside),IsCompact K→(∀y:C,b (r,y)∉K)→
        IsCompact {z:ℝ×C|z.1∈Ioo 0 r ∧ b z∈K}:=by
  intro b A graph bc
  have same(r:ℝ)(rpos:0<r)(small:r<r₀)(y:C):∃z,b (r,y)=H.actualOrbitProjection (J (r,z)).val:=by
    let i₀:=fun w:ℝ×C=>i (r,w.2)
    let h₀:=fun w:ℝ×C=>h (r,w.2)
    have hcs:Continuous h₀:=(hs r ⟨rpos,small⟩).comp continuous_snd
    obtain ⟨B,_,all⟩:=(H.other_end_actual_unbounded_stationary_graph_reaches_every_angle_on_its_own_orbit_and_has_the_same_physical_quotient_at_every_radius P pc i₀ h₀ hcs).1 (0:ℝ)
    obtain ⟨s,_,_,eq⟩:=all y
    have label:P.eval (-(h (r,P.eval s y))) (P.eval s y)=y:=congrArg Prod.snd eq
    have pair:A (r,P.eval s y)=(r,y):=Prod.ext rfl label
    exact ⟨P.eval s y,((graph r ⟨rpos,small⟩ (P.eval s y)).trans (congrArg b pair)).symm⟩
  have escape:=the_reference_map_escapes_every_actual_quotient_compact_uniformly_by_properness_of_the_same_R20_section_not_by_properness_of_the_auxiliary_reference_cut R r₀ rp l J physical edge near honest b same
  refine ⟨escape,?_⟩
  intro r rr K kc rim
  apply a_deep_actual_reference_collar_has_compact_preimages_away_from_its_true_truncation_rim b r₀ r rr.1 rr.2 bc _ K kc rim
  intro T tc
  obtain ⟨a,ap,_,never⟩:=escape T tc
  exact ⟨a,ap,never⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.actual_positive_section_reconstruction_alone_produces_escape_of_the_entire_stationary_reference_and_compact_local_inverse_fibres_past_every_true_working_rim
