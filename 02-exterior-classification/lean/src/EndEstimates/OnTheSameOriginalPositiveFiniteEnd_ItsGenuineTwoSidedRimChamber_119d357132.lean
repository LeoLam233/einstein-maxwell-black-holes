import C30RTod6TheSameTruePositiveEndKeepsItsPhysicalMetricAndItsClosedParameterSignedExtensionSeparateWhilePayingEveryLateFillingObserverInBothStationaryHands
import C30RTod6TheChosenTrueSignedOrdinaryOrMixedSpacetimeReceiverItselfSuppliesEveryMeasuredFirstJetUsedByItsRecedingPhysicalCompactFillingRoots
import C30RTod6OnTheOriginalOrdinaryAndBothMixedPositiveEndsTheSameCompactCapAlreadyContainsEveryTrappedPhysicalMaterialFlightOfAllLateMaximalRoots
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ContinuousLinearMap ClassificationInput Tod4 WedgeEdge TopologicalSpace Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford Tod3.StationaryRicci Tod3.Recovery
open scoped Topology BigOperators ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
local notation "V"=>SpaceModel
local notation "E"=>SpaceTimeModel
local notation "Ω"=>(ℝ×ℝ)
local notation "I₀"=>Icc (0:ℝ) 1
universe uT
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S][TopologicalSpace C]{τ:ℝ}



/-- The compact solutions, their original material clock and their actual raw metric determine the cutoff themselves.  No separate convergence, measured annular atlas, smooth reflected limit or stationary-normal estimate is an input.  The chart and the cut are fixed before the family of actual zeros is supplied. -/
theorem c30rTod6_the_same_original_native_compact_solutions_and_their_own_canonical_true_positive_observers_have_small_physical_lapse_on_every_sufficiently_late_fixed_sphere_of_a_prefixed_signed_sector_without_choosing_their_measurements
 (H:ClassificationInput (M:=M) (S:=S))(Qe:ActualNormalizedErnstPotentials H)
 (N:RestActualOriginalPhysicalEndReceipt H τ){Y:Type*}[TopologicalSpace Y]
 (e:OpenPartialHomeomorph (C30RBase H) (ℝ×Y))(k:OpenPartialHomeomorph Y Ω)(act:StationaryFlow Y)
 (X:E→M)(Q g:ℝ→Cov2)(raw Omega:Opens E)(g₁:Cov2)(κ μ ν B:ℝ)(kp:0<κ)(mp:0<μ)(np:0<ν)(bn:0≤B)
 (σ lo:ℝ)(squ:σ^2=1)(y:Ω)(O:Opens Ω)(yo:y∈O)
 (atOwn:C30RTod6TruePositiveErnstAndVelocityRoom Qe X g₁ raw)
 (clock:c30rTod6TheOriginalPuncturedMaterialClockWorksOnEveryTruePositiveCompactSupport H N e k act X raw μ ν κ σ lo y)
 (observer:c30rTod6OneGenuineSelectedEndChartHasItsOwnCenteredPhysicalObserverBook Qe X g Omega κ μ ν B y)
 (geom:c30rTod6TheActualFiniteEndOwnsItsPhysicalCompactnessEntry Q (fun s=>restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)) raw
   (c30rTod6ActualRegularAngularPoint (0,y)) μ ν)
 (orig:∀s∈I₀,EqOn (Q s) (restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)) (c30rTod6GenuineTwoOpenPositiveAxes raw))
 (sameActual:∀s∈I₀,EqOn (g s) (restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)) (c30rTod6GenuineTwoOpenPositiveAxes raw))
 (xs:∀z∈c30rTod6GenuineTwoOpenPositiveAxes raw,ContMDiffAt NativeSpaceTimeModel STModel ∞ X z)
 (v₀:ℝ)(vi:v₀∈I₀)(fb ab:ℝ)(fp:0≤fb)(ap:0≤ab)(velocity:E→Ω)
 (joint:∀s∈I₀,∀z∈raw,∀i j:Ix4,ContDiffAt ℝ ∞ (fun a:ℝ×E=>g a.1 a.2 i j) (s,z))
 (exterior:∀z∈c30rTod6GenuineTwoOpenPositiveAxes raw,X z∈H.outside)
 (factor:∀s∈I₀,∀z∈c30rTod6GenuineTwoOpenPositiveAxes raw,0<c30rGlobalL Qe s (X z) ∧ (c30rGlobalL Qe s (X z))^(1/3:ℝ)≤fb)
 (own:∀z,c30rTod6PhysicalNullRelabel μ ν z∈c30rTod6GenuineTwoOpenPositiveAxes raw→
    ContinuousAt velocity z ∧ ‖c30rTod6OriginalAngularVelocityInTheRegularSpatialSheet (velocity z)‖≤ab ∧
    mfderiv STModel STModel X (c30rTod6PhysicalNullRelabel μ ν z)
      (c30rTod6PhysicalNullRelabel μ ν (c30rTod6TrueRegularBoostField (σ*κ) (velocity z) z))=H.T (X (c30rTod6PhysicalNullRelabel μ ν z))):
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 ∃ε₀>0,∀ε∈Ioc (0:ℝ) ε₀,
 let q:=fun x:V×ℝ=>e.symm (-Real.log (ε*x.1 0),act.eval (-x.2) (k.symm (y+ε • (x.1 1,x.1 2))))
 let f:=fun z:E=>c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ z
 let Dpos:Set V:=ball (0:V) 1∩{x|0<x 0}
 ∀η buffer:ℝ,0<η→0<buffer→∃b width:ℝ,0<b ∧ 0<width ∧ width<buffer ∧
 ∀{T:ℕ→Type uT}[∀n,TopologicalSpace (T n)][∀n,T2Space (T n)][∀n,ChartedSpace V (T n)][∀n,IsManifold CutModel ∞ (T n)]
 (A:∀n,ActualSpatialMetricAtlas (T n))(D:∀n,ActualFillingNativeADMAtlas (A n))(P:∀n,OpenPartialHomeomorph (C30RBase H) (T n))
 (δ:ℝ)(s levels cuts:ℕ→ℝ),(∀n,s n∈Icc δ 1)→0≤δ→Tendsto cuts atTop atTop→
 ∀u:∀n,T n→ᵇℝ,(∀n p,ContDiffOn ℝ ∞ (u n∘((A n).chart p).symm) ((A n).chart p).target)→
 (∀n,(D n).pressureAdmissible (levels n) (u n))→(∀n,actualFillingCompactADMPhysicalResidual (A n) (D n) (levels n) (u n)=0)→
 (∀n p x,x∈((A n).chart p).target→∃L:E≃L[ℝ]E,∀v w,chartB ((D n).metricAt (levels n) p) (actualAxisRepack.symm (0,x)) v w=graphMinkowskiPair (L v) (L w))→
 let U:=fun n:ℕ=>c30rTod6EntireOriginalMovingAnnulus k y ε (cuts n) lo
 (∀n p x,p∈(P n).source→x∈(P n).source→x∈(extChartAt CutModel p).source→let j:=extChartAt CutModel p
  P n x∈((A n).chart (P n p)).source ∧ (A n).chart (P n p) (P n x)=j x ∧ ∀t:ℝ,(D n).metricAt (levels n) (P n p) (actualAxisRepack.symm (t,j x))=c30rGSharpFromOriginal N Qe p (s n) (actualAxisRepack.symm (t,j x)))→
 (∀n,∀x∈U n,∀t:ℝ,q (x,t)∈(P n).source ∧ ContMDiffAt 𝓘(ℝ,V×ℝ) CutModel ∞ q (x,t))→
 (∀n,∃h:V→ℝ,ContDiffOn ℝ ∞ h (U n) ∧ ∀x∈U n,|h x|≤B ∧ (∀t:ℝ,σ*t=u n (P n (q (x,t))) ↔ t=h x))→
 ∃h:ℕ→V→ℝ,
 (∀n,∀x∈U n,|h n x|≤B ∧ ∀t:ℝ,σ*t=u n (P n (q (x,t))) ↔ t=h n x) ∧
 (∀n,∀x∈Dpos,x∈U n→let qr:=q (x,h n x);
    (N.product (u n (P n qr),qr)).val=X (f (actualAxisRepack.symm (h n x,x)))) ∧
 ∀ρ∈Ioc (0:ℝ) width,∀ᶠ n in atTop,∀x:V,
 (s n,(y.1+ε*x 1,y.2+ε*x 2))∈closedBall (v₀,y) b→ε*x 0=ρ→
 c30rTod6EveryOriginalBaseNormalOfThisActualFiniteMeridianHasSmallLapse Qe X μ ν κ ε y (s n) (h n) x η:=by
 classical
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 obtain ⟨τ₀,m,tpos,mpos,start⟩:=c30rTod6_the_actual_prescribed_finite_end_receiver_keeps_its_own_original_event_metric_and_parameter_for_all_the_native_height_measurements_of_the_same_receding_compact_maximal_roots H Qe X g Omega κ μ ν B kp mp np bn y observer
 obtain ⟨S₀,_,covers,setup⟩:=start (closedBall (0:V) 1) (isCompact_closedBall _ _)
 obtain ⟨ε₀,ep₀,Z,support⟩:=setup N e k act raw g₁ atOwn σ lo clock
 refine ⟨ε₀,ep₀,?_⟩;intro ε he q f Dpos η buffer pp buf
 obtain ⟨lands,_same,box,pick⟩:=support ε he
 obtain ⟨isO,ne,sub,pos,O₁,r,atY,_,rp,coords,flights⟩:=
   c30rTod6_the_same_actual_compact_support_used_to_measure_the_receding_fillings_already_contains_every_signed_positive_flight_needed_to_produce_their_rim_limit μ ν κ ε B kp he.1 y O yo Z raw S₀ covers lands box
 let D₀:Opens V:=⟨Dpos,isO⟩
 obtain ⟨b,width,bp,wp,wb,price⟩:=c30rTod6_the_actual_positive_metric_and_its_signed_extension_on_the_same_open_positive_quadrant_together_pay_all_late_physical_meridian_lapses_in_both_time_orientations Qe X Q g raw μ ν κ ε B τ₀ m r 1 mp np kp he.1 bn tpos mpos rp zero_lt_one y O₁ atY geom orig sameActual xs v₀ vi fb ab fp ap velocity joint exterior factor σ squ own flights η buffer pp buf
 refine ⟨b,width,bp,wp,wb,?_⟩
 intro T _ _ _ _ A D P δ s levels cuts belong dp cutsTo u smooth pressure zero lor U retained fields graph
 obtain ⟨h,F,a,fiber,same,exhaust,cover,caps,measured⟩:=
   pick D₀ ne sub pos A D P δ s levels cuts belong dp cutsTo u smooth pressure zero lor retained fields graph
 exact ⟨h,fiber,same,price D₀ coords δ s h F a dp belong cover (fun j=>(caps j).1) exhaust measured⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_same_original_native_compact_solutions_and_their_own_canonical_true_positive_observers_have_small_physical_lapse_on_every_sufficiently_late_fixed_sphere_of_a_prefixed_signed_sector_without_choosing_their_measurements
