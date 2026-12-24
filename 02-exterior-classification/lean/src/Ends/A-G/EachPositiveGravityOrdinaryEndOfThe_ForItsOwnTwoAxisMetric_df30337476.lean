import C30RSeatEndsTheZeroSectionOfTheActualCompletedNondegenerateNormalRoomIsTotallyGeodesicForItsOwnPhysicalMetricFromTheTwoUnchangedAngularAxisTracesR2
open Set Filter Function Topology TopologicalSpace
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]



/-- The two axial variables are a smooth extension of the same physical metric,
not an assertion that an absent corner is an event of M. Every positive
quadrant point is simultaneously in the true exterior and reads both fields. -/
theorem the_same_counted_positive_gravity_ordinary_end_has_a_totally_geodesic_angular_zero_section_in_its_own_nonsingular_two_axis_metric_and_charged_extension
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
    (T:ℝ)(hp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace (ℝ×ℝ) ↥c.val)
    (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))(κ:ℝ)(kp:0<κ)
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ):
    letI :ChartedSpace (ℝ×ℝ) ↥c.val:=ch
    let Q:=if up then H else H.horizonTimeReverse
    let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
    ∀y:↥c.val,let e:=chartAt (ℝ×ℝ) y
      let b:=e y
      let X:=fun z:ℝ×(ℝ×(ℝ×ℝ))=>J z.1 (z.2.1,e.symm z.2.2)
      let Y:=X∘actualSingleNullCollarRead;let L:=Y∘gncActualLogQuadrant κ
      let z₀:=b.1 • eAxis 2+b.2 • eAxis 3
      ∃U:Opens SpaceTimeModel,z₀∈U ∧ ∃G F₀:Cov2,
        (∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) U ∧ ContDiffOn ℝ ∞ (fun z=>F₀ z i j) U) ∧
        (∀z∈U,(G z).det<0) ∧
        (∀z∈U,0<z 0→0<z 1→G z=restMassActualNativeSpacetimeTensorPull L H.g z ∧
          F₀ z=restMassActualNativeSpacetimeTensorPull L H.F z ∧ L z∈H.outside) ∧
        (∀z∈U,G z 0 1=1/2 ∧ G z 1 1=0 ∧ G z 1 2=0 ∧ G z 1 3=0) ∧
        ActualRegisteredNormalFormOfTheCompletedArm κ T G U ∧
        (∀z∈U,z 0=0∨z 1=0→let x:=gncActualMeanSmoothQuadrantCore κ z
          G z 2 2=restMassActualNativeSpacetimeTensorPull Y H.g x 2 2 ∧
          G z 2 3=restMassActualNativeSpacetimeTensorPull Y H.g x 2 3 ∧
          G z 3 3=restMassActualNativeSpacetimeTensorPull Y H.g x 3 3) ∧
        (∀z∈U,z 0=0→z 1=0→∀i j:Ix4,(i=2∨i=3)→(j=2∨j=3)→christoffel G z 0 i j=0 ∧ christoffel G z 1 i j=0):=by
  letI :ChartedSpace (ℝ×ℝ) ↥c.val:=ch
  intro Q J y e b X Y L z₀
  obtain ⟨U,hit,G,F₀,sm,det,read,rows,normal,screen⟩:=
    the_same_positive_gravity_normalized_end_packet_has_a_smooth_two_axis_model_for_its_own_metric_and_Faraday_field_at_every_original_angular_point R c up T hp D ch u V N κ kp model y
  refine ⟨U,hit,G,F₀,sm,det,read,rows,normal,screen,?_⟩
  intro z hz za zb
  exact the_unchanged_electrovac_angular_metric_on_both_axes_of_the_true_completed_normal_room_makes_its_zero_section_totally_geodesic κ T G (restMassActualNativeSpacetimeTensorPull Y H.g) U z hz za zb (ne_of_lt (det z hz)) normal (fun i j=>(sm i j).1) screen
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_counted_positive_gravity_ordinary_end_has_a_totally_geodesic_angular_zero_section_in_its_own_nonsingular_two_axis_metric_and_charged_extension
