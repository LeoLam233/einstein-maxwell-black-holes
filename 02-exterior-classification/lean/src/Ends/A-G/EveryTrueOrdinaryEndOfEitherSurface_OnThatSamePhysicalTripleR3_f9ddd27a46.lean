import C30RSeatEndsEveryActualCountedOrdinaryHorizonCarriesOneCommonSignedContinuationOfItsThreeOriginalADMPotentialsOnItsWholeAngularBodyAtEveryRealGeneratorTimeWithOneExactPeriodR4
import C30RSeatEndsTheThreeActualADMPotentialsOfAnOriginalCountedOrdinaryEndConvergeInEveryScaledDerivativeAtEveryRealAffineTimeToTheThreeTracesOnItsOwnOriginalAngleR5
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.RestHarmonic Tod3.Recovery Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "RC" => (ModelWithCorners.prod RModel PC)
local notation "RRC" => (ModelWithCorners.prod RModel RC)
local notation "V₃" => (ℝ×(ℝ×ℝ))
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

theorem the_counted_original_normalized_gaussian_end_of_either_surface_gravity_owns_one_smooth_periodic_triple_of_actual_ADM_potentials_and_uniform_all_order_scaled_estimates_on_that_very_triple
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
 (R:OriginalC30RSignedDegreeSection H)(F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
 (c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c)(up:Bool)(T κ:ℝ)
 (ch:ChartedSpace Y ↥c.val)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ)
 (period:∃p>0,∀x∈c.val,F p x=x):
 letI:ChartedSpace Y ↥c.val:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
 ∃p>0,∃δ>0,∃g:ℝ×(ℝ×↥c.val)→V₃,ContMDiff RRC 𝓘(ℝ,V₃) ∞ g ∧
  (∀r∈Ioo (0:ℝ) δ,∀v y,g (r,v,y)=(adm.electric (J r (v,y)),adm.magnetic (J r (v,y)),adm.twist (J r (v,y)))) ∧
  (∀r v y,g (r,v+p,y)=g (r,v,y)) ∧
  ∀i:↥c.val,
 let e:=chartAt Y i;let K:=actualSingleNullCollarRead
 let L:=fun z:E=>g ((K z).1,(K z).2.1,e.symm (K z).2.2)
 ∃d>0,∃a>0,Metric.closedBall (e i) a⊆e.target ∧
 let W:=K ⁻¹' (Ioo (-d) d×ˢ((univ:Set ℝ)×ˢMetric.ball (e i) a))
 ∀ f:E→ℝ,(f=(fun z=>(L z).1) ∨ f=(fun z=>(L z).2.1) ∨ f=(fun z=>(L z).2.2))→
     ActualTrueNearHorizonWordPrice W f :=by
 classical
 letI:ChartedSpace Y ↥c.val:=ch
 intro Q J
 obtain ⟨p,pp,δ,dp,g,gs,ag,periodic⟩:=the_same_actual_counted_ordinary_gaussian_has_one_signed_periodic_smooth_triple_agreeing_with_all_three_literal_original_ADM_potentials_at_every_angle_and_every_real_affine_time adm R F c D up T κ ch u V N model period
 refine ⟨p,pp,δ,dp,g,gs,ag,periodic,?_⟩
 exact every_signed_periodic_representative_of_the_same_three_physical_ADM_potentials_on_one_counted_ordinary_end_has_uniform_all_order_near_horizon_convergence_on_its_own_angle adm R F c D up T κ ch u V N model p δ pp dp g gs ag periodic
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_counted_original_normalized_gaussian_end_of_either_surface_gravity_owns_one_smooth_periodic_triple_of_actual_ADM_potentials_and_uniform_all_order_scaled_estimates_on_that_very_triple
