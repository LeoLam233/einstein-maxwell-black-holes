import C30RSeatEndsTheNormalizedPositiveGravityPhysicalEndOwnsItsWholeCanonicalSignedGaussianAtlasWithTheContinuousOriginalTripletAndItsTrueTimeGeneratorOnThoseVerySameRooms
import C30RSeatEndsTheContinuousSignedADMTripletAtAnOrdinaryRindlerFootIsExactlyTheOneTrueWholeEndTraceEvenThoughTheGenuineAffineTimeDivergesR2
import C30RSeatEndsTheTrueOrdinaryAngularGeneratorOnItsSignedRindlerFootHasExactlyTheSignedDerivativeOfItsOwnStationaryFlowInTheActualReceivingAngleR2
import C30RSeatEndsAnyOriginalCountedOrdinaryGaussianSpacetimeOwnsASingleSmoothAngularADMPotentialTripleThroughUnboundedPhysicalTimeAndEveryMovingLabelWithTheSameTrace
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
theorem the_same_actual_normalized_ordinary_positive_end_produces_a_whole_stationary_angular_ADM_trace_and_its_fully_registered_stationary_velocity_on_every_unchanged_signed_Gaussian_room
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)(R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)[CompactSpace ↥c.val](up:Bool)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))(κ:ℝ)(kp:0<κ)
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ)(period:∃s>0,∀x∈c.val,F s x=x):
 letI:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
 ∃tr:↥c.val→ℝ×ℝ×ℝ,∃A:∀i:↥c.val,ActualNativeGaussianFermiWriter H J κ T i,
 ∃B:∀i,OriginalCountedSignedSharpOrdinaryRoom Qe adm (A i),ContMDiff PC 𝓘(ℝ,ℝ×ℝ×ℝ) ∞ tr ∧ (∀s y,tr (D.P.eval s y)=tr y) ∧
 ∀i,let z:=nativeArmOriginalCenter i;let a:=chartAt Ω i
  tr i=((B i).electric z,(B i).magnetic z,(B i).twist z) ∧ physicalSharpArmAxis ((B i).vel z)=orientedStationaryTime up 1 • deriv (fun s:ℝ=>a (D.P.eval s i)) 0:=by
 classical
 letI:ChartedSpace Ω ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro Q J
 obtain ⟨tr,ts,invar,price⟩:=the_original_pure_gaussian_rim_of_either_nonnegative_gravity_has_one_smooth_angular_potential_triple_with_a_genuine_uniform_original_event_limit_without_any_affine_time_bound adm R F c D up T κ ch u V N model period
 choose A B smooth act using the_same_normalized_ordinary_positive_end_owns_a_signed_canonical_atlas_preserving_the_continuous_three_original_ADM_traces_and_the_actual_stationary_generator_on_its_very_same_rooms adm Qe qa qb qψ R c up T tp D ch u V N κ kp model
 refine ⟨tr,A,B,ts,invar,?_⟩
 intro i z θ
 have iz:z∈(B i).O:=by
   have it:=(B i).cast_foot i (B i).center
   have footEq:z=c30rTod5LiftArmScreen (θ i):=by
     ext n;fin_cases n <;>simp [z,θ,nativeArmOriginalCenter,c30rTod5LiftArmScreen,eAxis]
   rw [footEq]
   simpa only [zero_smul,add_zero] using (B i).inside _ it 0 ⟨le_rfl,(B i).pos.le⟩
 have same:=the_true_signed_potentials_on_the_real_positive_wedge_have_the_unique_original_angular_trace_at_the_axis_using_uniformity_in_the_original_affine_time adm J κ kp i tr price (B i).O (B i).O.isOpen iz (fun p:E=>((B i).electric p,(B i).magnetic p,(B i).twist p)) (smooth i)
   (fun q h a b=>let p:=(B i).native q h a b;Prod.ext p.2.1 (Prod.ext p.2.2.1 p.2.2.2))
 refine ⟨same.symm,?_⟩
 rw [act i]
 exact the_genuine_original_ordinary_stationary_Killing_generator_has_exactly_its_signed_angular_velocity_at_the_true_foot_of_the_unchanged_Gaussian_Rindler_reader H J up κ kp.ne' D.P model.2.2.2.2.2.2.2.2.1 i
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_actual_normalized_ordinary_positive_end_produces_a_whole_stationary_angular_ADM_trace_and_its_fully_registered_stationary_velocity_on_every_unchanged_signed_Gaussian_room
