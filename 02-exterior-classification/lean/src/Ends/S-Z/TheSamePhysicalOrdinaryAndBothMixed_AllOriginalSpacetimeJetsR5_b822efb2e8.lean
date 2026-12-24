import C30RSeatEndsTheActualSymmetricLorentzExtensionItselfMatchesEverySpacetimeDerivativeOfTheUnsymmetrizedOriginalPhysicalFamilyToArbitraryUniformNormalOrder
import C30RSeatEndsAClosedOriginalParameterFamilyOnTheSamePhysicalFiniteHorizonRoomCarriesOneSmoothSymmetricLorentzExtensionWithExactlyItsOwnFieldsOnTheExteriorAndItsOppositeR3
import C30RSeatEndsTheOriginalCanonicalTwoNormalCornerOnEachOrdinaryOrMixedNondegenerateEndHasItsActualSymmetricOppositeInertiaAndAWholePositiveThreePlaneAtEveryParameterR3
import C30RSeatEndsEveryRealOrdinaryAndBothTypesOfMixedPositiveGravityEndOwnTheAllOrderParameterUniformOppositeQuadrantGermOfTheirOwnOriginalStationaryFields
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
theorem every_genuine_positive_gravity_ordinary_mark_admits_one_smooth_Lorentzian_opposite_reflection_on_a_common_open_physical_parameter_room_with_all_normal_and_angular_words_uniformly_flat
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
 obtain ⟨A,W,O,po,wo,rev,fields,flat⟩:=each_actual_ordinary_positive_gravity_material_end_has_one_uniform_reflection_with_arbitrary_order_spacetime_agreement_across_each_original_label adm Qe qa qb qψ R c up T tp D ch u V N κ kp model i
 let p:=c30rTod5LiftArmScreen ((chartAt Ω i) i)
 have a:=the_same_actual_ordinary_nondegenerate_corner_supplies_its_own_symmetric_opposite_fixed_axis_gram_with_negative_normal_difference_and_entire_positive_three_plane_for_every_original_parameter Qe adm A W 1 1 zero_lt_one zero_lt_one
 refine ⟨A,W,?_⟩
 have axis:actualGraphNormalRadius p=0:=by simp [p,actualGraphNormalRadius,c30rTod5LiftArmScreen,eAxis]
 obtain ⟨U,up,sub,back,lor⟩:=the_already_selected_physical_finite_face_angular_readers_of_the_canonical_family_own_a_common_smooth_symmetric_lorentzian_extension_on_one_actual_reflected_neighborhood_of_the_exact_same_angular_point Qe (actualArmSpacetimeRead J κ i) W.g O p po axis (fun s hs z hz=>W.signed s hs z (wo hz)) fields a
 refine ⟨U,up,sub.trans wo,back,lor,?_⟩
 intro y hy zero
 refine the_symmetric_signed_lorentz_extension_itself_keeps_all_spacetime_words_of_the_actual_original_physical_parameter_family_to_arbitrary_uniform_radial_order
   (Icc (0:ℝ) 1) isCompact_Icc U W.g (fun s hs z hz=>W.signed s hs z (wo (sub hz))) back ?_ y hy zero
 intro s ss
 have f:=lor s ss
 exact ⟨f.1,f.2.1,f.2.2.2.2.1⟩


theorem the_same_true_normal_chart_at_every_actual_fully_or_partly_attained_positive_gravity_mark_admits_one_smooth_Lorentzian_opposite_reflection_on_a_common_open_physical_parameter_room_with_all_normal_and_angular_words_uniformly_flat
 {C':Type*}[TopologicalSpace C'](H:ClassificationInput (M:=M) (S:=S))(G:(ℝ×ℝ)×C'→M)
 {τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(κ T a d:ℝ)(gt:1<a)(dp:0<d)(i:C')
 (A:OriginalCountedPhysicalRindlerPatch H G κ i)(W:OriginalCountedSignedSharpRindlerRoom Qe adm A)
 (ret:∀q∈truePositiveNormalSquare d,(a*q.1,q.2/a)∈truePositiveNormalSquare d→∀y,H.flow.eval T (G (q,y))=G ((a*q.1,q.2/a),y))
:
 let x:=c30rTod5LiftArmScreen (A.θ i)
 ∃U:Opens E,x∈U ∧ (U:Set E)⊆W.O ∧ MapsTo actualFaceReflectLinear U U ∧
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
 have pk:p∈W.K:=W.cast_foot i W.center
 obtain ⟨O,po,wo,rev,fields,flat⟩:=all_actual_physical_return_rooms_on_both_mixed_rindler_ends_have_one_uniform_reflection_with_arbitrary_order_spacetime_agreement_even_at_the_missing_original_spacetime_corner H G adm Qe κ T a d gt dp i A W ret p pk
 have a:=the_same_actual_mixed_nondegenerate_corner_supplies_its_own_symmetric_opposite_fixed_axis_gram_with_negative_normal_difference_and_entire_positive_three_plane_for_every_original_parameter Qe adm A W 1 1 zero_lt_one zero_lt_one
 have axis:actualGraphNormalRadius p=0:=by simp [p,actualGraphNormalRadius,c30rTod5LiftArmScreen,eAxis]
 obtain ⟨U,up,sub,back,lor⟩:=the_already_selected_physical_finite_face_angular_readers_of_the_canonical_family_own_a_common_smooth_symmetric_lorentzian_extension_on_one_actual_reflected_neighborhood_of_the_exact_same_angular_point Qe A.X W.g O p po axis (fun s hs z hz=>W.signed s hs z (wo hz)) fields a
 refine ⟨U,up,sub.trans wo,back,lor,?_⟩
 intro y hy zero
 refine the_symmetric_signed_lorentz_extension_itself_keeps_all_spacetime_words_of_the_actual_original_physical_parameter_family_to_arbitrary_uniform_radial_order
   (Icc (0:ℝ) 1) isCompact_Icc U W.g (fun s hs z hz=>W.signed s hs z (wo (sub hz))) back ?_ y hy zero
 intro s ss
 have f:=lor s ss
 exact ⟨f.1,f.2.1,f.2.2.2.2.1⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_genuine_positive_gravity_ordinary_mark_admits_one_smooth_Lorentzian_opposite_reflection_on_a_common_open_physical_parameter_room_with_all_normal_and_angular_words_uniformly_flat
#print axioms EMClassification.C30RSeatEnds.the_same_true_normal_chart_at_every_actual_fully_or_partly_attained_positive_gravity_mark_admits_one_smooth_Lorentzian_opposite_reflection_on_a_common_open_physical_parameter_room_with_all_normal_and_angular_words_uniformly_flat
