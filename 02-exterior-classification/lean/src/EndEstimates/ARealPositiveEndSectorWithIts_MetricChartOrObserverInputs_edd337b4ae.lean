import C30RTod6TheActualSignedFiniteFieldAndItsOriginalPositivePhysicalMetricProduceOneOpenFullParameterComparisonSectorUsingTheirOwnKillingErnstAndAngularData
import C30RTod6OnTheSameOriginalPositiveFiniteEndEveryActualNativeCompactFillingRootPaysAllItsFixedMeridianLapsesLocallyFromItsUncutOrbitalEquationAndItsGenuineTwoSidedRimChamber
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
variable {M S Y:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S][TopologicalSpace Y]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

/-- This is a statement only about genuine compact equation zeros and their uncut original
orbit law: there is no availability assumption on unsolved parameter levels. Each
quantifier over a true base-unit normal includes precisely the three tangents to that
same graph, in either choice of future sign. -/
def c30rTod6TheActualClosedParameterMeridianOfNativeRootsPaysItsOwnUniformFixedRadiusLapse
 (Qe:ActualNormalizedErnstPotentials H)(N:RestActualOriginalPhysicalEndReceipt H τ)
 (e:OpenPartialHomeomorph (C30RBase H) (ℝ×Y))(k:OpenPartialHomeomorph Y Ω)(act:StationaryFlow Y)
 (X:E→M)(κ μ ν B σ lo:ℝ)(y:Ω)(v₀:ℝ):Prop:=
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
 c30rTod6EveryOriginalBaseNormalOfThisActualFiniteMeridianHasSmallLapse Qe X μ ν κ ε y (s n) (h n) x η

/-- No separate undeformed data, Ernst tensors, empirical inclination, reflection or
signed-limit compactness premise remains at the native-equation interface. -/
theorem c30rTod6_one_true_signed_finite_sector_its_own_material_clock_and_actual_observer_supply_every_fixed_positive_comparison_radius_for_the_original_compact_equations
 (Qe:ActualNormalizedErnstPotentials H)(N:RestActualOriginalPhysicalEndReceipt H τ)
 (e:OpenPartialHomeomorph (C30RBase H) (ℝ×Y))(k:OpenPartialHomeomorph Y Ω)(act:StationaryFlow Y)
 (X:E→M)(g:ℝ→Cov2)(g₁:Cov2)(Omega:Opens E)(κ μ ν B σ lo:ℝ)(kp:0<κ)(mp:0<μ)(np:0<ν)(bn:0≤B)
 (squ:σ^2=1)(y:Ω)(v₀:ℝ)(vi:v₀∈I₀)(angular:ℝ×Ω→Ω)
 (data:c30rTod6TheTruePhysicalEndHasAllFixedSectorInputsOnItsOwnFoot Qe X g g₁ Omega y κ σ angular)
 (obs:c30rTod6OneGenuineSelectedEndChartHasItsOwnCenteredPhysicalObserverBook Qe X g Omega κ μ ν B y)
 (clock:∀raw:Opens E,c30rTod5LiftArmScreen y∈raw→c30rTod6TheOriginalPuncturedMaterialClockWorksOnEveryTruePositiveCompactSupport H N e k act X raw μ ν κ σ lo y):
 c30rTod6TheActualClosedParameterMeridianOfNativeRootsPaysItsOwnUniformFixedRadiusLapse Qe N e k act X κ μ ν B σ lo y v₀:=by
 classical
 obtain ⟨raw,fb,ab,centre,_,fp,ap,own,wedge,orig,ph,joint,factor,push⟩:=data
 have geom:=wedge μ ν mp np
 have own₀:=own
 obtain ⟨v,rows,hgs,hvs,he,hb,ht⟩:=own₀
 have xs:∀z∈c30rTod6GenuineTwoOpenPositiveAxes raw,ContMDiffAt NativeSpaceTimeModel STModel ∞ X z:=fun z hz=>(rows z hz).1.1
 have out:∀z∈c30rTod6GenuineTwoOpenPositiveAxes raw,X z∈H.outside:=fun z hz=>(rows z hz).2.1
 exact c30rTod6_the_same_original_native_compact_solutions_and_their_own_canonical_true_positive_observers_have_small_physical_lapse_on_every_sufficiently_late_fixed_sphere_of_a_prefixed_signed_sector_without_choosing_their_measurements H Qe N e k act X
   (fun s=>originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (g s))) g raw Omega g₁ κ μ ν B kp mp np bn σ lo squ y ⊤ (by trivial)
   own (clock raw centre) obs geom orig ph xs v₀ vi fb ab fp ap
   (c30rTod6OriginalMaterialAngularVelocityIF angular) joint out factor (push μ ν)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_one_true_signed_finite_sector_its_own_material_clock_and_actual_observer_supply_every_fixed_positive_comparison_radius_for_the_original_compact_equations
