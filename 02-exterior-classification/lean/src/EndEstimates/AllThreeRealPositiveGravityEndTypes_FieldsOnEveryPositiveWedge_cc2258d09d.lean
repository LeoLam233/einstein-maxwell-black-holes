import C30RTod6TheActualReflectedSharpMetricOfTheSamePositiveGravityRoomIsGenuinelyJointlySmoothThroughTheAxisOnAnyRealClockCoveringTheClosedPhysicalDeformationInterval
import C30RTod6TheRealClosedPhysicalIntervalIncludingBothEndpointsInheritsUniformReflectedFirstJetPricesByLiftingOnlyTheAnalyticClockAndKeepingEachPhysicalHalfGraphUnchanged
import C30RSeatEndsTheSamePhysicalOrdinaryAndBothMixedNondegenerateHorizonMarksHaveOneHonestCommonLorentzianDoubleNormalExtensionForTheEntireDeformationAndAllOriginalSpacetimeJetsR5

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci
open TopologicalSpace Metric
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "PC" => 𝓘(ℝ,ℝ×ℝ)
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]


variable [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
theorem c30rTod6_each_ordinary_positive_gravity_mark_owns_the_same_genuinely_jointly_smooth_original_signed_deformation_family_on_its_actual_physical_neighborhood_through_both_closed_parameter_endpoints
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)(R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))(κ:ℝ)(kp:0<κ)
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ):
 letI:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
 ∀i:↥c.val,∃A:ActualNativeGaussianFermiWriter H J κ T i,∃W:OriginalCountedSignedSharpOrdinaryRoom Qe adm A,
 let p:=c30rTod5LiftArmScreen ((chartAt Ω i) i)
 ∃U:Opens E,p∈U ∧ (U:Set E)⊆W.O ∧ MapsTo actualFaceReflectLinear U U ∧
 (∀k l:Ix4,ContDiffOn ℝ ∞ (fun u:ℝ×E=>originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g (c30rTod6ClosedPhysicalClock u.1))) u.2 k l) (Prod.snd ⁻¹' (U:Set E))) ∧
 (∀s∈Icc (0:ℝ) 1,let Q:=originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g s))
   (∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>Q z i j) U) ∧ (∀z,(Q z).transpose=Q z) ∧ actualGraphFaceMetricPull Q=Q ∧
   (∀z∈U,originalFiniteFaceLorentzInertia (Q z)) ∧ (∀z∈U,0≤z 0→0≤z 1→Q z=W.g s z) ∧
   (∀z∈U,0<z 0→0<z 1→Q z=restMassActualNativeSpacetimeTensorPull (actualArmSpacetimeRead J κ i) (c30rGlobalSharpTensor Qe s) z) ∧
   (∀z∈U,z 0≤0→z 1≤0→∀i j,Q z i j=actualGraphFaceMetricSign i*actualGraphFaceMetricSign j*W.g s (actualFaceReflectLinear z) i j)) ∧
 ∀y:E,y∈U→actualGraphNormalRadius y=0→∃r>0,closedBall y r⊆U ∧
 ∀(n:ℕ)(I:List Ix4)(i j:Ix4),∃L≥0,∀s∈Icc (0:ℝ) 1,∀z∈closedBall y r,
 |actualFaceAxisWord actualFaceAmbientAxis I (fun w=>originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g s)) w i j-W.g s w i j) z|≤L*(actualGraphNormalRadius z)^n:=by
 classical
 letI:ChartedSpace Ω ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro Q J i
 obtain ⟨A,W,U,point,sub,rev,old,flat⟩:=
   every_genuine_positive_gravity_ordinary_mark_admits_one_smooth_Lorentzian_opposite_reflection_on_a_common_open_physical_parameter_room_with_all_normal_and_angular_words_uniformly_flat adm Qe qa qb qψ R c up T tp D ch u V N κ kp model i
 refine ⟨A,W,U,point,sub,rev,?_,old,flat⟩
 obtain ⟨clock,range,_,_⟩:=c30rTod6_the_actual_closed_deformation_parameter_has_a_continuous_exact_lift_through_one_smooth_open_real_clock
 apply c30rTod6_the_same_actual_canonical_chamber_metric_after_the_original_two_null_reflections_is_jointly_smooth_in_all_spacetime_and_open_covering_parameter_variables_including_the_axis
   (Icc (0:ℝ) 1) c30rTod6ClosedPhysicalClock clock range U W.g (fun s hs z hz=>W.signed s hs z (sub hz)) rev
 intro s hs
 let B:=originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g s))
 have t:=old s hs
 exact ⟨B,t.1,t.2.2.1,t.2.2.2.2.1⟩

theorem c30rTod6_both_attained_and_missing_corner_mixed_positive_gravity_marks_own_the_same_genuinely_jointly_smooth_original_signed_deformation_family_on_their_actual_physical_neighborhood_through_both_closed_parameter_endpoints
 {C':Type*}[TopologicalSpace C'](H:ClassificationInput (M:=M) (S:=S))(G:(ℝ×ℝ)×C'→M)
 {τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(κ T a d:ℝ)(gt:1<a)(dp:0<d)(i:C')
 (A:OriginalCountedPhysicalRindlerPatch H G κ i)(W:OriginalCountedSignedSharpRindlerRoom Qe adm A)
 (ret:∀q∈truePositiveNormalSquare d,(a*q.1,q.2/a)∈truePositiveNormalSquare d→∀y,H.flow.eval T (G (q,y))=G ((a*q.1,q.2/a),y))
:
 let x:=c30rTod5LiftArmScreen (A.θ i)
 ∃U:Opens E,x∈U ∧ (U:Set E)⊆W.O ∧ MapsTo actualFaceReflectLinear U U ∧
 (∀k l:Ix4,ContDiffOn ℝ ∞ (fun u:ℝ×E=>originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g (c30rTod6ClosedPhysicalClock u.1))) u.2 k l) (Prod.snd ⁻¹' (U:Set E))) ∧
 (∀s∈Icc (0:ℝ) 1,let Q:=originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g s))
   (∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>Q z i j) U) ∧ (∀z,(Q z).transpose=Q z) ∧ actualGraphFaceMetricPull Q=Q ∧
   (∀z∈U,originalFiniteFaceLorentzInertia (Q z)) ∧ (∀z∈U,0≤z 0→0≤z 1→Q z=W.g s z) ∧
   (∀z∈U,0<z 0→0<z 1→Q z=restMassActualNativeSpacetimeTensorPull A.X (c30rGlobalSharpTensor Qe s) z) ∧
   (∀z∈U,z 0≤0→z 1≤0→∀i j,Q z i j=actualGraphFaceMetricSign i*actualGraphFaceMetricSign j*W.g s (actualFaceReflectLinear z) i j)) ∧
 ∀y:E,y∈U→actualGraphNormalRadius y=0→∃r>0,closedBall y r⊆U ∧
 ∀(n:ℕ)(I:List Ix4)(i j:Ix4),∃L≥0,∀s∈Icc (0:ℝ) 1,∀z∈closedBall y r,
 |actualFaceAxisWord actualFaceAmbientAxis I (fun w=>originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g s)) w i j-W.g s w i j) z|≤L*(actualGraphNormalRadius z)^n:=by
 classical
 intro p
 obtain ⟨U,point,sub,rev,old,flat⟩:=
   the_same_true_normal_chart_at_every_actual_fully_or_partly_attained_positive_gravity_mark_admits_one_smooth_Lorentzian_opposite_reflection_on_a_common_open_physical_parameter_room_with_all_normal_and_angular_words_uniformly_flat H G adm Qe κ T a d gt dp i A W ret
 refine ⟨U,point,sub,rev,?_,old,flat⟩
 obtain ⟨clock,range,_,_⟩:=c30rTod6_the_actual_closed_deformation_parameter_has_a_continuous_exact_lift_through_one_smooth_open_real_clock
 apply c30rTod6_the_same_actual_canonical_chamber_metric_after_the_original_two_null_reflections_is_jointly_smooth_in_all_spacetime_and_open_covering_parameter_variables_including_the_axis
   (Icc (0:ℝ) 1) c30rTod6ClosedPhysicalClock clock range U W.g (fun s hs z hz=>W.signed s hs z (sub hz)) rev
 intro s hs
 let B:=originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g s))
 have t:=old s hs
 exact ⟨B,t.1,t.2.2.1,t.2.2.2.2.1⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_each_ordinary_positive_gravity_mark_owns_the_same_genuinely_jointly_smooth_original_signed_deformation_family_on_its_actual_physical_neighborhood_through_both_closed_parameter_endpoints
#print axioms EMClassification.C30RSeatEnds.c30rTod6_both_attained_and_missing_corner_mixed_positive_gravity_marks_own_the_same_genuinely_jointly_smooth_original_signed_deformation_family_on_their_actual_physical_neighborhood_through_both_closed_parameter_endpoints
