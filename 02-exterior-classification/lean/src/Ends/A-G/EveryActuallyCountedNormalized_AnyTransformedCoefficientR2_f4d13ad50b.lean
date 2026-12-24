import C30RSeatEndsTheSameFixedNormalizedPositiveOrdinaryPhysicalEndBuildsTheSignedGaussianSharpFieldsItsOriginalAngularGeneratorAndOneInvariantContinuousADMTraceThroughoutTheAtlasR2
import C30RSeatEndsThePhysicalOriginAngularScreenAndTheStationaryVelocityUseExactlyTheSameTwoChartDerivativesOnTheOverlapOfAnyOrdinaryGaussianRoomR2
import C30RSeatEndsTheFourUnchangedAngularLegsInTheTwoAxisGaussianCornerReadItsActualEntireBilinearScreenWithoutAnExtraMetricChoice
import C30RSeatEndsTheOriginalAngularBlockOfTheSameOrdinaryFermiMetricAtItsSignedFootIsThePhysicalMeasuredCapScreenByARealPositiveDiagonalLimitR3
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
theorem the_actual_ordinary_material_Gaussian_and_fixed_cap_own_together_the_undeformed_screen_the_true_stationary_velocity_and_all_three_ADM_traces_in_every_chart_needed_by_the_installed_barrier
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
 ∀X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥c.val,X.γ=c30rTod5MeasuredOrdinaryAxisAngularScreen H V →
 ∀k:↥c.val,∀m∈(chartAt Ω k).target,
 let a:=chartAt Ω k;let y:=a.symm m;let b:=chartAt Ω y;let L:=fderiv ℝ (b∘a.symm) m
 let z₀:=c30rTod5LiftArmScreen (b y);let g₀:=c30rTod5GenuineMixedLimitingAngularGram (A y).G (b y)
 let γ:=c30rTod5LiteralAngularGramWrittenIn X.γ a m
 let v:=orientedStationaryTime up 1 • deriv (fun t:ℝ=>a (D.P.eval t y)) 0
 tr y=((B y).electric z₀,(B y).magnetic z₀,(B y).twist z₀) ∧
 (∀u w:Ω,γ u w=g₀ (L u) (L w)) ∧ L v=physicalSharpArmAxis ((B y).vel z₀):=by
 classical
 letI:ChartedSpace Ω ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro Q J
 obtain ⟨tr,A,B,ts,ti,fields⟩:=the_same_actual_normalized_ordinary_positive_end_produces_a_whole_stationary_angular_ADM_trace_and_its_fully_registered_stationary_velocity_on_every_unchanged_signed_Gaussian_room adm Qe qa qb qψ R c up T tp D ch u V N κ kp model period
 refine ⟨tr,A,B,ts,ti,?_⟩
 intro X γeq k m hm a y b L z₀ g₀ γ v
 obtain ⟨O,oo,oc,ot,δ,dp,arm,jets,_⟩:=model.1 y
 have zero(w:ℝ×↥c.val):J 0 w=V w:=by
   change Q.actualExpBase (V w,(0:ℝ) • N w)=V w
   rw [zero_smul];exact congrArg Prod.fst (Q.actualExpPhase_zero_launch (V w))
 have vs:ContMDiff (RModel.prod PC) STModel ∞ V:=model.2.2.2.2.2.2.2.2.2.1
 have slots:=the_true_angular_four_tensor_slots_of_an_actual_completed_ordinary_Gaussian_room_at_its_native_center_are_exactly_the_same_original_screen_installed_in_the_cap V J κ T (orientedStationaryTime up T) δ kp tp dp y (A y) X γeq zero vs O oo oc ot arm jets
 have own:g₀=c30rTod5LiteralAngularGramWrittenIn X.γ b (b y):=the_original_four_angular_entries_of_one_signed_Gaussian_screen_determine_its_whole_measured_angular_bilinear_form_at_the_very_same_native_center y κ (A y).G _ slots
 have xy:=the_same_two_true_ordinary_angular_charts_transport_both_legs_of_the_native_screen_and_the_exact_original_stationary_velocity_by_their_joint_coordinate_derivative X.γ D.P model.2.2.2.2.2.2.2.2.1 (orientedStationaryTime up 1) k m hm
 have zEq:z₀=nativeArmOriginalCenter y:=by
   ext n;fin_cases n <;>simp [z₀,b,nativeArmOriginalCenter,c30rTod5LiftArmScreen,eAxis]
 rw [zEq]
 refine ⟨(fields y).1,?_,xy.2.trans (fields y).2.symm⟩
 intro u w;rw [own];exact xy.1 u w
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_ordinary_material_Gaussian_and_fixed_cap_own_together_the_undeformed_screen_the_true_stationary_velocity_and_all_three_ADM_traces_in_every_chart_needed_by_the_installed_barrier
