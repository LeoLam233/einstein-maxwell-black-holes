import C30RSeatEndsEveryBoundedRepresentativeOfTheLogarithmicMaterialPhaseReadsExactlyTheSameIntrinsicLimitingMetricAndFaradayTensorOnTheActualNormalizedCorotatingAnnulusR5
import C30RSeatEndsTheOriginalMetricAndElectromagneticFieldOnEveryActualDegenerateMaterialReaderPayTheirNativeJetRatesOnAnyCompactFourDimensionalSubroomWithTheSameRadialThreshold
import C30RSeatEndsThePhysicalCompactPhaseAndItsLaunchPointAlwaysHaveOneGenuineReceivingGaussianRoomWithUniformlyPositiveMaterialWidthForAllNearbyNormalizedEventsR4
import C30RSeatEndsTheSameTrueCorotatingDilatedEventReadsBothOriginalPhysicalFourTensorsByExactlyTheComposedNativeJacobianInsideEveryRealPositiveReceivingRoomR3
import C30RSeatEndsUniformAllOrderLinearTensorErrorOnTheEntireCorotatingAnnulusComesFromGenuinePossiblyDifferentPhysicalReceivingChartsOnLocalPhaseAndLaunchRoomsR2
open Set Function Filter Topology
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
variable [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C]


/-- All spacetime orders of both original fields on the genuine rescaled
extreme end. No representative, chart cover, extra model, or remainder is
an input. The radius, time and angle come from this very same counted J. -/
theorem the_original_metric_and_Faraday_form_of_the_same_counted_extreme_end_converge_at_linear_rate_in_every_four_dimensional_jet_to_their_actual_normalized_corotating_model_on_each_fixed_annulus
 {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 (R:OriginalC30RSignedDegreeSection H){P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N 0):
 letI:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let j:=fun (r:ℝ)(z:ℝ×↥c.val)=>Q.actualExpBase (V z,r • N z)
 ∀A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H j i,
 (∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)→
 ∀Γ:↥c.val→ℝ,ContMDiff PC RModel ∞ Γ→(∀x,0<Γ x)→ActualOriginalScreenSolenoidalDensity A Γ→
 OriginalRadiallyNormalizedMetricOfTheSameDegenerateHorizon A Γ→
 ∀(W:(x:↥c.val)→TangentSpace PC x)(Φ:↥c.val×ℝ→↥c.val),
 (∀i y:↥c.val,y∈(chartAt Ω i).source→chartAt Ω i y∈Metric.ball (chartAt Ω i i) (A i).d→
 mfderiv PC PC (chartAt Ω i) y (W y)=chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Ω i).symm) (chartAt Ω i y))→
 ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ→(∀x,Φ (x,0)=x)→
 (∀x,IsMIntegralCurve (fun t=>Φ (x,t)) W)→(∀x s t,Φ (x,s+t)=Φ (Φ (x,s),t))→
 (∀s y,Γ (Φ (y,s))=Γ y)→
 (∀s x,∀v w:TangentSpace PC x,actualOriginalChargedTangentGram A (Φ (x,s))
  (mfderiv PC PC (fun z=>Φ (z,s)) x v) (mfderiv PC PC (fun z=>Φ (z,s)) x w)=actualOriginalChargedTangentGram A x v w)→
 (∃a>0,∀x,Φ (x,a)=x)→
 ∀(i:↥c.val)(K:Set E),IsCompact K→(∀z∈K,0<axisRead 1 z ∧ chargedGaussianAngleProjection z∈(chartAt Ω i).target)→
 ∀em:Bool,let b:=if em then H.F else H.g
  let h:=if em then actualCorotatingLimitingFaraday A Γ Φ i else actualCorotatingLimitingMetric A Γ W Φ i
  let g:=fun ε:ℝ=>restMassActualNativeSpacetimeTensorPull (originalChargedScaledCorotatingEvent j i Γ Φ ε) b
  ∃η>0,∀a b:Ix4,∀I:List Ix4,∃C₀≥0,∀ε∈Ioo (0:ℝ) η,∀z∈K,
    |gncActualOrdinaryWord I (fun w=>g ε w a b-h w a b) z|≤C₀*ε:=by
 classical
 letI:ChartedSpace Ω ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro Q j A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso per i K kc positive em b h g
 obtain ⟨x,hx⟩:=c.property
 have cx:connectedComponent x=c.val:=hx
 have geom:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 x
 letI:CompactSpace ↥c.val:=isCompact_iff_compactSpace.mp (cx ▸ geom.2.1)
 letI:Nonempty ↥c.val:=⟨⟨x,cx ▸ mem_connectedComponent⟩⟩
 letI:T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
 letI:T2Space (edgeOf R.sectionSet):=inferInstanceAs (T2Space (edgeOf R.sectionSet))
 letI:T2Space ↥c.val:=inferInstanceAs (T2Space ↥c.val)
 letI:ConnectedSpace ↥c.val:=isConnected_iff_connectedSpace.mp (cx ▸ geom.2.2.1)
 letI:SecondCountableTopology ↥c.val:=ChartedSpace.secondCountable_of_sigmaCompact Ω (M:=↥c.val)
 letI:MeasurableSpace ↥c.val:=borel _
 letI:BorelSpace ↥c.val:=⟨rfl⟩
 obtain ⟨τ,tP,tFull⟩:=per
 obtain ⟨f,phase⟩:=the_actual_periodic_material_action_has_one_compact_representative_of_each_original_logarithmic_phase_simultaneously_on_the_whole_angle Φ grp τ tP tFull
 choose d dp db price using fun k=>
  the_same_actual_counted_charged_gaussian_writer_supplies_both_physical_fields_and_every_compact_four_dimensional_subroom_to_its_moving_angular_receiver R c up T tp D ch u V N model k (A k) (owns k).2
 apply the_actual_tensor_on_a_fixed_material_annulus_has_a_single_uniform_linear_jet_price_when_each_genuine_local_receiver_reads_the_original_tensor_and_one_common_model (Icc 0 τ) K isCompact_Icc kc f (fun ε _=>(phase ε).1) g h
 intro p hp
 have lp:=positive p.2 hp.2
 obtain ⟨k,B,bp,O,oo,op,sp,maps,live⟩:=
   an_arbitrary_actual_phase_and_positive_launch_point_has_a_genuine_smooth_receiving_gaussian_room_with_a_finite_ratio_bound_and_its_own_original_angle_width A d dp Γ gs W Φ sm ic i p lp.1 lp.2
 let Y₀:=originalChargedGaussianAngularWriter j k
 let G:=fun ε:ℝ=>actualCoordinatePull (actualNHDilation ε) (restMassActualNativeSpacetimeTensorPull Y₀ b)
 let H₀:=if em then (A k).A.field else (A k).A.metric
 let Ψ:=actualChargedCorotatingReceiver i k Γ Φ
 let room:=originalChargedGaussianWrittenRoom B (Metric.ball (chartAt Ω k k) (d k))
 have ro:IsOpen room:=(isOpen_Ioo.prod (isOpen_univ.prod Metric.isOpen_ball)).preimage actualSingleNullCollarRead.continuous
 obtain ⟨η,ηp,raw⟩:=price k B bp
 obtain ⟨width0,widthPos,rw₀⟩:=every_genuine_bounded_positive_receiving_ratio_reaches_its_own_smooth_original_four_dimensional_material_room_at_all_sufficiently_small_dilations k (A k) B (d k) bp (db k)
 obtain ⟨gs₀,hs₀,rates⟩:=raw em
 refine ⟨O,room,Ψ,G,H₀,min η width0,oo,op,ro,lt_min ηp widthPos,sp,maps,?_⟩
 have le₁{ε:ℝ}(ep:ε∈Ioo (0:ℝ) (min η width0)):ε∈Ioo (0:ℝ) η:=⟨ep.1,ep.2.trans_le (min_le_left _ _)⟩
 have le₂{ε:ℝ}(ep:ε∈Ioo (0:ℝ) (min η width0)):ε∈Ioo (0:ℝ) width0:=⟨ep.1,ep.2.trans_le (min_le_right _ _)⟩
 refine ⟨fun a l ε ep=>gs₀ a l ε (le₁ ep),hs₀,?_,?_,?_⟩
 · intro L lc lr a l I;obtain ⟨m,mp,rate⟩:=rates L lc lr a l I
   exact ⟨m,mp,fun ε ep=>rate ε (le₁ ep)⟩
 · intro ε ep z oz
   have q:=live (f ε,z) oz
   exact the_dilated_corotating_original_spacetime_event_reads_its_actual_metric_and_Faraday_form_by_the_true_corotating_jacobian_in_every_genuine_receiving_room j b i k Γ gs W Φ sm ic inv ε (f ε) ep.1 z q.1 q.2.1 (phase ε).2 q.2.2.1 (rw₀ ε (le₂ ep) _ (maps oz))
 · intro q oq
   have pr:=live q oq
   have both:=the_true_limiting_metric_and_Faraday_tensor_of_the_actual_corotating_launch_annulus_are_the_same_in_every_bounded_phase_and_its_own_genuine_receiving_angle_room A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso i k q.1 q.2 pr.1 pr.2.1 pr.2.2.1 (Metric.ball_subset_ball (db k) pr.2.2.2)
   cases em
   · exact both.1.symm
   · exact both.2.symm
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_metric_and_Faraday_form_of_the_same_counted_extreme_end_converge_at_linear_rate_in_every_four_dimensional_jet_to_their_actual_normalized_corotating_model_on_each_fixed_annulus
