import C30RSeatEndsEveryFiniteRatioWindowInTheActualChargedExtremeEndHasItsUniformAllTimeLinearMetricAndFaradayJetLimitWithRespectToThePhysicalSmallRadiusInItsOwnReferenceRoomR2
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


/-- A literal compact subset of the four-variable receiving room is
projected into the earlier price on all time lines over one radial/angle
compact. The actual field, the room and its limiting model all stay fixed. -/
theorem the_same_actual_counted_charged_gaussian_writer_supplies_both_physical_fields_and_every_compact_four_dimensional_subroom_to_its_moving_angular_receiver
 {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 (R:OriginalC30RSignedDegreeSection H){P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N 0):
 letI:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let j:=fun (r:ℝ)(z:ℝ×↥c.val)=>Q.actualExpBase (V z,r • N z)
 ∀(i:↥c.val)(A:OriginalNativeChargedHorizonRoom H j i),originalHorizonDataDependOnTheSameActualAngularPlane A.A→
 ∃d>0,d≤A.d ∧ ∀B>0,∃η>0,
 let O:=originalChargedGaussianWrittenRoom B (Metric.ball (chartAt Ω i i) d)
 ∀em:Bool,let Y₀:=originalChargedGaussianAngularWriter j i
  let G:=fun ε:ℝ=>actualCoordinatePull (actualNHDilation ε) (restMassActualNativeSpacetimeTensorPull Y₀ (if em then H.F else H.g))
  let h:=if em then A.A.field else A.A.metric
  (∀a b ε,ε∈Ioo (0:ℝ) η→ContDiffOn ℝ ∞ (fun z=>G ε z a b) O) ∧
  (∀a b,ContDiffOn ℝ ∞ (fun z=>h z a b) O) ∧
  (∀L:Set E,IsCompact L→L⊆O→∀a b (I:List Ix4),∃C₀≥0,∀ε∈Ioo (0:ℝ) η,∀z∈L,
    |gncActualOrdinaryWord I (fun w=>G ε w a b-h w a b) z|≤C₀*ε):=by
 classical
 letI:ChartedSpace Ω ↥c.val:=ch
 intro Q j i A hA
 obtain ⟨d,dp,dd,all⟩:=all_genuine_finite_ratio_windows_of_the_original_counted_extreme_material_writer_have_the_same_uniform_metric_and_Faraday_expansion_at_all_material_times R c up T tp D ch u V N model i A hA
 refine ⟨d,dp,dd,?_⟩
 intro B bp
 obtain ⟨η,pp,_,rd⟩:=all B bp
 refine ⟨η,pp,?_⟩
 intro O em Y₀ G h
 let K₀:=Ioo (-B) B×ˢMetric.ball (chartAt Ω i i) d
 let pr:=fun z:E=>(axisRead 1 z,chargedGaussianAngleProjection z)
 have pc:Continuous pr:=(axisRead 1).continuous.prodMk chargedGaussianAngleProjection.continuous
 have pull:MapsTo pr O K₀:=fun _ m=>⟨m.1,m.2.2⟩
 have paid (L:Set E)(lc:IsCompact L)(lr:L⊆O)(a b:Ix4):
   GenuineSmallRadiusNativeJetLimit η O L (fun ε z=>G ε z a b) (fun z=>h z a b):=by
   let K:=pr '' L
   have kr:K⊆K₀:=by rintro _ ⟨z,zl,rfl⟩;exact pull (lr zl)
   have r₁:=rd K (lc.image pc) kr a b
   have restrict {f:ℝ→E→ℝ}{k:E→ℝ}(v:GenuineSmallRadiusNativeJetLimit η O {z:E|pr z∈K} f k):
     GenuineSmallRadiusNativeJetLimit η O L f k:=by
     refine ⟨v.smooth,v.limit,?_⟩;intro I
     obtain ⟨m,mp,rate⟩:=v.rate I
     exact ⟨m,mp,fun ε ep z hz=>rate ε ep z (mem_image_of_mem pr hz)⟩
   cases em
   · exact restrict r₁.1
   · exact restrict r₁.2
 exact ⟨fun a b=>(paid ∅ isCompact_empty (empty_subset _) a b).smooth,
   fun a b=>(paid ∅ isCompact_empty (empty_subset _) a b).limit,
   fun L lc lr a b=>(paid L lc lr a b).rate⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_actual_counted_charged_gaussian_writer_supplies_both_physical_fields_and_every_compact_four_dimensional_subroom_to_its_moving_angular_receiver
