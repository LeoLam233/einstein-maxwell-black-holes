import C30RSeatEndsEveryActualExtremeCorotatingRatioRoomPaysItsOwnFourMetricDeterminantAndAllOriginalMetricFaradayAndStationaryOneJetPricesOnAllRealTimesForOneUniformPositiveRangeOfPhysicalScales
import C30RSeatEndsTheThreeActualMarkedPotentialsOfTheNormalizedKillingFieldAreUniformlyBoundedInTheirLiteralADMUnitsAlongTheWholeTrueTimeAxisOfAnExtremeCorotatingAnnulusR2
import C30RSeatEndsTheUnrotatedActualMarkedFaradayHodgeAndTheTwoHomogeneouslyCorrectedKomarTensorsHaveOneUniformFourAxisBoundFromTheSameOriginalMetricVelocityJetsAndTheTwoLiteralADMPotentialsR3
open Set Function Filter Topology
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
variable [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C]


open MeasureTheory
open Tod3.Recovery EMClassification.Tod3.SpinObstruction.C30RSeatSpin

theorem the_same_actual_extreme_corotating_end_uniformly_bounds_all_four_axis_components_of_the_original_unrotated_metric_Faraday_Hodge_and_the_two_corrected_Komar_fields_in_the_true_ADM_normalization_at_all_real_times
 {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 {time:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H time)
 (R:OriginalC30RSignedDegreeSection H){P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (period:∃a>0,∀y∈c.val,P a y=y)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Y ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N 0)
 (cycles:∀z:NativeChain ↥c.val 1,nativeDel1 ↥c.val z=0→∃v:NativeChain ↥c.val 2,nativeDel2 ↥c.val v=z):
 letI:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let j:=fun (r:ℝ)(z:ℝ×↥c.val)=>Q.actualExpBase (V z,r • N z)
 ∀A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H j i,
 (∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)→
 ∀Γ:↥c.val→ℝ,ContMDiff PC RModel ∞ Γ→(∀x,0<Γ x)→ActualOriginalScreenSolenoidalDensity A Γ→
 OriginalRadiallyNormalizedMetricOfTheSameDegenerateHorizon A Γ→
 ∀(W:(x:↥c.val)→TangentSpace PC x)(Φ:↥c.val×ℝ→↥c.val),
 (∀i y:↥c.val,y∈(chartAt Y i).source→chartAt Y i y∈Metric.ball (chartAt Y i i) (A i).d→
 mfderiv PC PC (chartAt Y i) y (W y)=chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Y i).symm) (chartAt Y i y))→
 ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ→(∀x,Φ (x,0)=x)→
 (∀x,IsMIntegralCurve (fun t=>Φ (x,t)) W)→(∀x s t,Φ (x,s+t)=Φ (Φ (x,s),t))→
 (∀s y,Γ (Φ (y,s))=Γ y)→
 (∀s x,∀v w:TangentSpace PC x,actualOriginalChargedTangentGram A (Φ (x,s))
  (mfderiv PC PC (fun z=>Φ (z,s)) x v) (mfderiv PC PC (fun z=>Φ (z,s)) x w)=actualOriginalChargedTangentGram A x v w)→
 (∃a>0,∀x,Φ (x,a)=x)→
 (∀s y,Γ (D.P.eval s y)=Γ y)→(∀s t y,D.P.eval s (Φ (y,t))=Φ (D.P.eval s y,t))→
 OriginalActualCorotatingChargedGaussianMetric A Γ Φ→
 ∀(i:↥c.val)(K:Set (ℝ×Y)),IsCompact K→K⊆Ioi (0:ℝ)×ˢMetric.ball (chartAt Y i i) (A i).d→
 let X:=originalChargedScaledCorotatingEvent j i Γ Φ
 let α:=adm.a⁻¹
 let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr adm.a0)
 let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr adm.a0) H.R
 let o:=knActualOrientationOnIdenticalOriginalRegion reg adm.orientation
 let a:=fun m=>α*adm.electric m
 let b:=fun m=>α*adm.magnetic m
 let DF:=actualOrientedDual adm.orientation H.g H.F
 let KR:=knActualPhysicalCorrectedRealTwo H' o a b
 let KI:=actualCorrectedTwistTwo H' o a b
 ∃δ>0,∃L≥0,∀ε∈Ioo (0:ℝ) δ,∀z:E,(axisRead 1 z,chargedGaussianAngleProjection z)∈K→∀k l:Ix4,
   |restMassActualNativeSpacetimeTensorPull (X ε) H.g z k l|≤L ∧
   |restMassActualNativeSpacetimeTensorPull (X ε) H.F z k l|≤L ∧
   |restMassActualNativeSpacetimeTensorPull (X ε) DF z k l|≤L ∧
   |restMassActualNativeSpacetimeTensorPull (X ε) KR z k l|≤L ∧
   |restMassActualNativeSpacetimeTensorPull (X ε) KI z k l|≤L:=by
 classical
 letI:ChartedSpace Y ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro Q j A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso per station comm static i K kc foot X α H' reg o a b DF KR KI
 have good:K⊆Ioi (0:ℝ)×ˢ(chartAt Y i).target:=fun z hz=>⟨(foot hz).1,(A i).sub ((A i).ball (Metric.ball_subset_closedBall (foot hz).2))⟩
 obtain ⟨δ,dp,ν,np,B,Bp,geo⟩:=every_true_normalized_extreme_ratio_annulus_owns_a_uniform_original_metric_determinant_and_all_written_metric_Faraday_and_stationary_one_jet_bounds_on_its_entire_physical_time_axis R c up period T tp D ch u V N model A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso per station comm static i K kc foot
 obtain ⟨η,ep,C,Cp,pots⟩:=the_original_extreme_corotating_writer_has_uniform_bounds_for_the_homogeneously_normalized_electric_magnetic_and_twist_potentials_of_the_same_marked_end_on_every_true_time adm R c D up T ch u V N model period cycles A owns Γ gs gp pde station W Φ read sm init ic grp inv per i K kc good
 obtain ⟨L,Lp,axes⟩:=the_unrotated_physical_metric_Faraday_Hodge_and_both_marked_corrected_Komar_fields_have_one_four_axis_budget_from_the_same_original_writer_in_the_literal_ADM_normalization adm (max B C) ν (Bp.trans (le_max_left _ _)) np
 refine ⟨min δ η,lt_min dp ep,L,Lp,?_⟩
 intro ε ee z hz
 obtain ⟨O,Vε,oo,inside,xs,live,vs,vel,data⟩:=geo ε ⟨ee.1,ee.2.trans_le (min_le_left _ _)⟩
 have g:=data z hz
 have h:=pots ε ⟨ee.1,ee.2.trans_le (min_le_right _ _)⟩ z hz
 apply axes (X ε) O oo xs live Vε vs vel z (inside hz)
 · intro k l m
   obtain ⟨gr,fr,vr,dgr,dvr⟩:=g.2 k l m
   exact ⟨gr.trans (le_max_left _ _),fr.trans (le_max_left _ _),vr.trans (le_max_left _ _),dgr.trans (le_max_left _ _),dvr.trans (le_max_left _ _)⟩
 · exact h.1.trans (le_max_right _ _)
 · exact h.2.1.trans (le_max_right _ _)
 · exact g.1
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_actual_extreme_corotating_end_uniformly_bounds_all_four_axis_components_of_the_original_unrotated_metric_Faraday_Hodge_and_the_two_corrected_Komar_fields_in_the_true_ADM_normalization_at_all_real_times
