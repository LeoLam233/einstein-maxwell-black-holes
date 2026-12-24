import C30RSeatEndsOnEveryAttainedOverlapOfACompletedArmTheOriginalMaterialAngleAndTheSameSignedAngularWriterHaveSmoothReciprocalChangesOfCoordinatesOnTheirEntireGermsR2
import C30RSeatEndsTheOriginalR20PartlyMissingComponentProducesItsTwoDisjointPhysicalCompletedArmsWithTheTrueSignedOriginalSpacetimeAtEveryRegisteredOverlapR9
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
local notation "Ω" => (ℝ×ℝ)
local notation "Z" => (ℝ×(ℝ×Ω))

/-- The actual open arm does not need an independently stipulated open
origin map, nor a different angular atlas in order to enter the corner:
all its overlap changes come from the original R20 registration itself. -/
theorem the_two_genuine_angular_changes_at_every_real_material_overlap_on_an_open_R20_arm_are_already_supplied_by_the_motion_and_sided_registry_of_the_same_original_section
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))
    (U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)(ou:IsOpen U)
    (dyn:NativeMixedLabelDynamics R P k U b)(C:Set (edgeOf R.sectionSet))(oc:IsOpen C)
    [ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]
    (J:ℝ→ℝ×C→M)(κ:ℝ)(each:∀v:C,∀h:v.val∈U,ActualPhysicalOverlapOfTheSameCompletedWedge J κ v (b ⟨v.val,h⟩).val.point)
    (y:C)(h:y.val∈U)(j:Z→M)(owned:ActualPhysicalOverlapWrittenBy J κ y (b ⟨y.val,h⟩).val.point j)
    (A:H.ActualDoubleAxisMark (b ⟨y.val,h⟩).val):
    let c:=chartAt Ω y;let z:=c y;let W:=fun v:Ω=>j (0,0,v)
    let old:=A.room.actualAngularLipImmersion;let angle:=A.room.actualDoubleAngle
    let forward:=angle∘W
    ∃reader:M→Ω,let backward:=reader∘old
      forward z=0 ∧ backward 0=z ∧ ContDiffAt ℝ ∞ forward z ∧ ContDiffAt ℝ ∞ backward 0 ∧
      (∀ᶠ v:Ω in 𝓝 z,backward (forward v)=v) ∧
      (∀ᶠ v:OriginalCornerTransversePlane A.room.axis in 𝓝 0,forward (backward v)=v) ∧
      ∀ᶠ v:C in 𝓝 y,∃vh:v.val∈U,W (c v)=(b ⟨v.val,vh⟩).val.point ∧
        forward (c v)=angle (b ⟨v.val,vh⟩).val.point ∧ backward (angle (b ⟨v.val,vh⟩).val.point)=c v:=by
  classical
  let E:=edgeOf R.sectionSet
  let V:Set C:=(Subtype.val:C→E) ⁻¹' U
  have vo:IsOpen V:=ou.preimage continuous_subtype_val
  let y':V:=⟨y,h⟩
  let inc:V→U:=fun v=>⟨v.val.val,v.property⟩
  have ic:Continuous inc:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have io:IsOpenMap inc:=by
    intro L openL
    let K:Set C:=(Subtype.val:V→C) '' L
    have ko:IsOpen K:=vo.isOpenEmbedding_subtypeVal.isOpenMap _ openL
    let G:Set E:=(Subtype.val:C→E) '' K
    have go:IsOpen G:=oc.isOpenEmbedding_subtypeVal.isOpenMap _ ko
    have eq:inc '' L=(Subtype.val:U→E) ⁻¹' G:=by
      ext v
      constructor
      · rintro ⟨l,hl,rfl⟩
        exact ⟨l.val,⟨l,hl,rfl⟩,rfl⟩
      · rintro ⟨u,⟨l,hl,eq⟩,q⟩
        exact ⟨l,hl,Subtype.ext ((congrArg (Subtype.val:C→E) eq).trans q)⟩
    rw [eq];exact go.preimage continuous_subtype_val
  let b':V→H.originalPhysicalSeparatedDoubleSurface:=b∘inc
  have s : ∀v:V,ActualPhysicalOverlapOfTheSameCompletedWedge J κ v.val (b' v).val.point:=fun v=>each v.val v.property
  obtain ⟨rd,a,d,f,g,e₁,e₂,near⟩:=
    the_original_material_corner_angle_and_its_actual_completed_arm_chart_have_mutually_inverse_smooth_angular_transitions_on_the_very_same_labelled_overlap V vo b' (dyn.continuousOrigin.comp ic) (dyn.originOpen.comp io) J κ s y' j owned A
  refine ⟨rd,a,d,f,g,e₁,e₂,?_⟩
  have fy : map (Subtype.val:V→C) (𝓝 y')=𝓝 y:=vo.isOpenEmbedding_subtypeVal.map_nhds_eq y'
  rw [←fy]
  apply eventually_map.mpr
  filter_upwards [near] with v hv
  exact ⟨v.property,hv⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_two_genuine_angular_changes_at_every_real_material_overlap_on_an_open_R20_arm_are_already_supplied_by_the_motion_and_sided_registry_of_the_same_original_section
