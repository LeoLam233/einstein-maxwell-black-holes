import C30RTod6OneActualOpenPositiveMaterialClockSuppliesAllTheNormalizedFillingAnnuliAndAllTheirNativeReadingsOverACompactCapTouchingTheMissingRim
import C30RTod6TheOriginalCenteredAngularReceiverOfEachGenuinePositiveEndOwnsAWholeOpenBookForItsPhysicalFillingRootsOnThatVeryWriterWithoutReselectingTheChart
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ContinuousLinearMap ClassificationInput Tod4 WedgeEdge TopologicalSpace Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford Tod3.StationaryRicci Tod3.Recovery
open scoped Topology BigOperators ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
local notation "V"=>SpaceModel
local notation "E"=>SpaceTimeModel
local notation "Ω"=>(ℝ×ℝ)
universe uT
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S][TopologicalSpace C]{τ:ℝ}


/-- The punctured height atlas and limiting PDE will be used on this very
X, with its original central Lorentz room. The finite covering choice inside
the measured end book can no longer replace X by a different receiving chart.
The same actual compact solutions, physical events, parameter and heights
are retained on all complementary positive supports. -/
theorem c30rTod6_the_actual_prescribed_finite_end_receiver_keeps_its_own_original_event_metric_and_parameter_for_all_the_native_height_measurements_of_the_same_receding_compact_maximal_roots
 (H:ClassificationInput (M:=M) (S:=S))(Qe:ActualNormalizedErnstPotentials H)
 (X:E→M)(g:ℝ→Cov2)(O:Opens E)(κ μ ν B:ℝ)(kp:0<κ)(mp₀:0<μ)(np₀:0<ν)(bnon:0≤B)(y:Ω)
 (obs:c30rTod6OneGenuineSelectedEndChartHasItsOwnCenteredPhysicalObserverBook Qe X g O κ μ ν B y):
 ∃tmin m:ℝ,0<tmin ∧ 1≤m ∧ ∀Kcap:Set V,IsCompact Kcap→
 ∃S₀:Set V,IsCompact S₀ ∧ Kcap⊆S₀ ∧
 ∀(N:RestActualOriginalPhysicalEndReceipt H τ){Y:Type*}[TopologicalSpace Y]
  (e:OpenPartialHomeomorph (C30RBase H) (ℝ×Y))(k:OpenPartialHomeomorph Y Ω)(act:StationaryFlow Y)
  (raw:Opens E)(g₁:Cov2)(own:C30RTod6TruePositiveErnstAndVelocityRoom Qe X g₁ raw)(σ lo:ℝ),
 c30rTod6TheOriginalPuncturedMaterialClockWorksOnEveryTruePositiveCompactSupport H N e k act X raw μ ν κ σ lo y→
 ∃ε₀>0,∃Z:Opens E,∀ε∈Ioc (0:ℝ) ε₀,
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 let f:=fun z:E=>c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ z
 let G:=fun t:ℝ=>c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Qe t) μ ν κ ε y
 let q:=fun x:V×ℝ=>e.symm (-Real.log (ε*x.1 0),act.eval (-x.2) (k.symm (y+ε • (x.1 1,x.1 2))))
 MapsTo f Z (c30rTod6GenuineTwoOpenPositiveAxes raw) ∧
 (∀z∈Z,(N.product (σ*(actualAxisRepack z).1,q ((actualAxisRepack z).2,(actualAxisRepack z).1))).val=X (f z)) ∧
 (∀x∈S₀,0<x 0→∀t:ℝ,|t|≤B→actualAxisRepack.symm (t,x)∈Z) ∧
 ∀Dpos:Opens V,(Dpos:Set V).Nonempty→(Dpos:Set V)⊆Kcap→(∀x∈Dpos,0<x 0)→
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
 ∃(h:ℕ→V→ℝ)(F:C30RTod6OriginalUncutPhysicalFillingGeometry G s h)
   (a:ℕ→C30RTod6ActualGeometricMeasurementsOnOneOriginalFiniteComparisonAnnulus G δ s h),
  (∀n,∀x∈U n,|h n x|≤B ∧ ∀t:ℝ,σ*t=u n (P n (q (x,t))) ↔ t=h n x) ∧
  (∀n,∀x∈Dpos,x∈U n→let qr:=q (x,h n x);
    (N.product (u n (P n qr),qr)).val=X (f (actualAxisRepack.symm (h n x,x)))) ∧
  (∀K:Set V,IsCompact K→K⊆Dpos→∀ᶠ n in atTop,K⊆F.uncut n) ∧
  (⋃j:ℕ,ball (a j).z (a j).R)=(Dpos:Set V) ∧ (∀j,(a j).H=B ∧ (a j).M=m) ∧
  ∀x∈Dpos,
  (∀ᶠ n in atTop,let z:=actualGraphTiltedRepackImmersion (h n) x;let pp:=actualGraphVerticalPhysicalSlope (h n)
   tmin/(x 0)^2≤graphActualClockSquare (G (s n)) (axisRead 0) z ∧
   -chartB (G (s n)) z (stationaryGraphNormalCoord (G (s n)) pp z) (graphActualTemporalObserver (G (s n)) (axisRead 0) z)≤m) ∧
  ∀v∈Icc δ 1,∀t:ℝ,|t|≤B→let z:=actualAxisRepack.symm (t,endUnitAxis 0)
    let Gc:=c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Qe v) μ ν κ (ε*x 0) (y+ε • (x 1,x 2))
    IsUnit (Gc z).det ∧ (Gc z).transpose=Gc z ∧
    (∃T:E≃L[ℝ]E,∀w w',chartB Gc z w w'=graphMinkowskiPair (T w) (T w')) ∧ Gc z 0 0≤ -tmin:=by
 classical
 obtain ⟨W,wy,measured⟩:=obs
 let non:Nonempty ↥W:=⟨⟨y,wy⟩⟩
 let e:=W.openPartialHomeomorphSubtypeCoe non
 let point:↥W:=⟨y,wy⟩
 have source:∀i:↥W,(Set.univ:Set ↥W)⊆e.source:=fun _=>Subset.rfl
 obtain ⟨t,m,tp,mp,whole⟩:=
   c30rTod6_one_original_punctured_clock_window_over_the_physical_finite_end_cap_feeds_every_true_filling_root_and_its_signed_limit_without_a_second_metric_time_test H Qe (fun _:↥W=>e) (fun _=>X) (fun _=>g) (fun _=>O) (fun _=>Set.univ) κ μ ν B kp mp₀ np₀ bnon source measured
 obtain ⟨_i,_hit,localBook⟩:=whole point
 exact ⟨t,m,tp,mp,localBook⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_prescribed_finite_end_receiver_keeps_its_own_original_event_metric_and_parameter_for_all_the_native_height_measurements_of_the_same_receding_compact_maximal_roots
