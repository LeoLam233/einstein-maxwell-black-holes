import C30RSeatEndsEachGenuineNormalizedOrdinaryPositiveGravityEndItselfBuildsTheReflectionOfAllItsOriginalCanonicalMetricsOnOneSignedRoomOfItsOwnGaussianWriter
import C30RSeatEndsOneFixedSharpRoomOnEitherWhollyOrPartlyAttainedOriginalEndReflectsItsEntireCanonicalMetricFamilyAlongEveryPointOfThatVerySameTrueAngularFoot
import C30RSeatEndsTheSameCommonSignedFiniteFaceReflectionOfTheOriginalParameterFamilyPaysEverySpacetimeWordOfItsErrorToArbitraryOrderUniformlyAllTheWayToTheOriginalAxisR2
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
theorem each_actual_ordinary_positive_gravity_material_end_has_one_uniform_reflection_with_arbitrary_order_spacetime_agreement_across_each_original_label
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
 (∀s∈Icc (0:ℝ) 1,let B:=actualFaceNullBlendedMetric (W.g s)
 (∀k l,ContDiffOn ℝ ∞ (fun z=>B z k l) U) ∧ actualGraphFaceMetricPull B=B ∧
 (∀z∈U,0≤z 0→0≤z 1→B z=W.g s z) ∧
 ∀z∈U,0<z 0→0<z 1→B z=restMassActualNativeSpacetimeTensorPull (actualArmSpacetimeRead J κ i) (c30rGlobalSharpTensor Qe s) z) ∧
 ∀y:E,y∈U→actualGraphNormalRadius y=0→∃r>0,closedBall y r⊆U ∧
 ∀(n:ℕ)(I:List Ix4)(i j:Ix4),∃L≥0,∀s∈Icc (0:ℝ) 1,∀z∈closedBall y r,
 |actualFaceAxisWord actualFaceAmbientAxis I (fun w=>actualFaceNullBlendedMetric (W.g s) w i j-W.g s w i j) z|≤L*(actualGraphNormalRadius z)^n:=by
 classical
 letI:ChartedSpace Ω ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro Q J i
 obtain ⟨A,W,U,up,sub,rev,all⟩:=a_genuinely_normalized_ordinary_positive_gravity_end_supplies_a_single_signed_reflection_room_of_its_true_maximal_graph_ambient_Ernst_family_in_each_of_its_original_angular_coordinates adm Qe qa qb qψ R c up T tp D ch u V N κ kp model i
 refine ⟨A,W,U,up,sub,rev,all,?_⟩
 intro y hy zero
 exact a_fixed_real_signed_receiving_room_of_the_canonical_family_controls_every_spacetime_derivative_of_its_reflection_error_to_any_order_uniformly_in_the_real_deformation_parameter
   (Icc (0:ℝ) 1) isCompact_Icc U W.g (fun s hs z hz=>W.signed s hs z (sub hz)) rev
   (fun s hs=>(all s hs).1) (fun s hs=>(all s hs).2.2.1) y hy zero

theorem all_actual_physical_return_rooms_on_both_mixed_rindler_ends_have_one_uniform_reflection_with_arbitrary_order_spacetime_agreement_even_at_the_missing_original_spacetime_corner
 {C':Type*}[TopologicalSpace C'](H:ClassificationInput (M:=M) (S:=S))(G:(ℝ×ℝ)×C'→M)
 {τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(κ T a d:ℝ)(gt:1<a)(dp:0<d)(i:C')
 (A:OriginalCountedPhysicalRindlerPatch H G κ i)(W:OriginalCountedSignedSharpRindlerRoom Qe adm A)
 (ret:∀q∈truePositiveNormalSquare d,(a*q.1,q.2/a)∈truePositiveNormalSquare d→∀y,H.flow.eval T (G (q,y))=G ((a*q.1,q.2/a),y))
 (x:E)(xk:x∈W.K):
 ∃U:Opens E,x∈U ∧ (U:Set E)⊆W.O ∧ MapsTo actualFaceReflectLinear U U ∧
 (∀s∈Icc (0:ℝ) 1,let B:=actualFaceNullBlendedMetric (W.g s)
 (∀k l,ContDiffOn ℝ ∞ (fun z=>B z k l) U) ∧ actualGraphFaceMetricPull B=B ∧
 (∀z∈U,0≤z 0→0≤z 1→B z=W.g s z) ∧
 ∀z∈U,0<z 0→0<z 1→B z=restMassActualNativeSpacetimeTensorPull A.X (c30rGlobalSharpTensor Qe s) z) ∧
 ∀y:E,y∈U→actualGraphNormalRadius y=0→∃r>0,closedBall y r⊆U ∧
 ∀(n:ℕ)(I:List Ix4)(i j:Ix4),∃L≥0,∀s∈Icc (0:ℝ) 1,∀z∈closedBall y r,
 |actualFaceAxisWord actualFaceAmbientAxis I (fun w=>actualFaceNullBlendedMetric (W.g s) w i j-W.g s w i j) z|≤L*(actualGraphNormalRadius z)^n:=by
 classical
 obtain ⟨U,up,sub,rev,all⟩:=every_mark_of_the_same_already_counted_mixed_physical_room_has_a_single_actual_signed_reflection_neighborhood_for_all_original_sharp_parameters_without_a_spacetime_point_at_its_missing_corner H G adm Qe κ T a d gt dp i A W ret x xk
 refine ⟨U,up,sub,rev,all,?_⟩
 intro y hy zero
 exact a_fixed_real_signed_receiving_room_of_the_canonical_family_controls_every_spacetime_derivative_of_its_reflection_error_to_any_order_uniformly_in_the_real_deformation_parameter
   (Icc (0:ℝ) 1) isCompact_Icc U W.g (fun s hs z hz=>W.signed s hs z (sub hz)) rev
   (fun s hs=>(all s hs).1) (fun s hs=>(all s hs).2.2.1) y hy zero

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_actual_ordinary_positive_gravity_material_end_has_one_uniform_reflection_with_arbitrary_order_spacetime_agreement_across_each_original_label
#print axioms EMClassification.C30RSeatEnds.all_actual_physical_return_rooms_on_both_mixed_rindler_ends_have_one_uniform_reflection_with_arbitrary_order_spacetime_agreement_even_at_the_missing_original_spacetime_corner
