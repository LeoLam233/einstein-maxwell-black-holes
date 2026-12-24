import C30RSeatEndsTheEntireUniformNormalTubeOfTheOriginalPartlyMissingComponentCarriesTheActualStationaryClockOnAllOfItsAngularLabelsAndPreservesItsZeroTimeMaterialReferenceR2
import C30RSeatEndsTheGenuineOpenNormalInverseAtTheReceivingMaterialFootForcesAnyTwoStationaryScalesReadByTheSamePositivePhysicalTubeToBeIdenticalOnEveryOverlapR2
open Set Filter Function Topology TopologicalSpace
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic WedgeEdge
noncomputable section
local notation "Ω" => (ℝ×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- Only one true signed inverse at the receiving middle foot is needed; it is
irrelevant whether some other label has that same spacetime projection. Hence
the physical gains on every genuine middle/arm overlap are equal as scalars,
not merely equivalent cocycles after another gauge change. -/
theorem the_positive_stationary_gain_on_any_real_overlap_of_a_completed_arm_with_the_genuine_material_middle_is_unique_in_the_same_old_four_dimensional_receiver
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
    (U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)(h:H.originalPhysicalSeparatedDoubleSurface→ℝ)
    (W:Set ↥c.val)(wu:W⊆Subtype.val ⁻¹' U)(L:Set H.originalPhysicalSeparatedDoubleSurface)
    (onL:∀m,m∈L↔∃u:↥c.val,u∈closure W ∧ ∃hv:u.val∈U,b ⟨u.val,hv⟩=m)
    (square:let X:=H.originalPhysicalSeparatedDoubleSurface;let q:=fun m:X=>m.val.point
      let phase:=originalCornerNormalPhase q (fun m=>(B m).gaugedOutgoing (h m)) (fun m=>(B m).gaugedIncoming (h m))
      let J:=fun z:ℝ×ℝ×X=>H.actualExpBase (phase z.2.2 z.1 z.2.1)
      ∃δ>0,∀m∈L,∀a b:ℝ,|a|<δ→|b|<δ→MaterialRoomAt J (a,b,m))
    (F:StationaryFlow ↥c.val)(inv:∀s y,F.eval s y∈W↔y∈W)(f:Ω×↥c.val→M)
    (read:∀y∈W,∀ᶠ n:Ω in 𝓝 0,0<n.1→0<n.2→f (n,y)=partialMaterialMiddleFlight R c U b B h (n,y)):
    ∀(s:ℝ)(y:↥c.val),y∈W→∀g₁ g₂:ℝ,0<g₁→0<g₂→
      sameStationaryNormalFibre H.flow.eval F.eval f s y g₁→sameStationaryNormalFibre H.flow.eval F.eval f s y g₂→g₁=g₂:=by
  classical
  intro s y yw g₁ g₂ hp hq p₁ p₂
  let X:=H.originalPhysicalSeparatedDoubleSurface
  let q:=fun m:X=>m.val.point
  let phase:=originalCornerNormalPhase q (fun m=>(B m).gaugedOutgoing (h m)) (fun m=>(B m).gaugedIncoming (h m))
  let J:=fun z:ℝ×ℝ×X=>H.actualExpBase (phase z.2.2 z.1 z.2.1)
  let z:=F.eval s y
  have zw:z∈W:=(inv s y).2 yw
  have zu:z.val∈U:=wu zw
  let m:=b ⟨z.val,zu⟩
  have member:m∈L:=(onL _).2 ⟨z,subset_closure zw,zu,rfl⟩
  obtain ⟨δ,dp,signed⟩:=square
  have room:MaterialRoomAt J (0,0,m):=signed m member 0 0 (by simpa using dp) (by simpa using dp)
  apply two_positive_stationary_normal_gains_on_the_same_original_fibre_agree_if_the_recipient_has_its_genuine_signed_physical_normal_inverse H.flow.eval F.eval f s y g₁ g₂ hp hq p₁ p₂ m J room
  filter_upwards [read z zw] with n v
  intro a c'
  simpa only [partialMaterialMiddleFlight,dif_pos zu,originalCornerNormalPhase,J,phase,m,q] using v a c'
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_positive_stationary_gain_on_any_real_overlap_of_a_completed_arm_with_the_genuine_material_middle_is_unique_in_the_same_old_four_dimensional_receiver
