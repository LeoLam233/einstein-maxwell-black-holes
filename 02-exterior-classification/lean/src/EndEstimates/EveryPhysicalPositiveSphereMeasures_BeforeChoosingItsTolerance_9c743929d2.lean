import C30RTod6ARealPositiveEndSectorWithItsOriginalUncutClockPaysTheFixedRadiusLapseOfNativeCompactRootsWithoutAnyIndependentMetricChartOrObserverInputs
import C30RTod6AtEachTruePositiveFixedSphereTheArbitraryOriginalUnitNormalLapseDependsOnlyOnTheGermOfTheUniqueNativeRootAndEverySuchGermIsOnTheLateUncutPage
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


/-- A named material roof and its genuine first derivatives are retained, with no dependence on the tolerance used to measure a fixed sphere. The conclusion applies to every total representative of the very same uncut graph. -/
def c30rTod6EveryRegisteredSmoothPhysicalMeridianGraphHasTheFixedSphereLapseOfItsOwnNativeRoot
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
 ∀h:ℕ→V→ℝ,(∀n,∀x∈U n,∀t:ℝ,σ*t=u n (P n (q (x,t))) ↔ t=h n x)→
 (∀n,ContDiffOn ℝ ∞ (h n) (U n) ∧ ∀x∈U n,|h n x|≤B) ∧
 (∀n,∀x∈Dpos,x∈U n→let qr:=q (x,h n x);
    (N.product (u n (P n qr),qr)).val=X (f (actualAxisRepack.symm (h n x,x)))) ∧
 ∀ρ∈Ioc (0:ℝ) width,∀ᶠ n in atTop,∀x:V,
 (s n,(y.1+ε*x 1,y.2+ε*x 2))∈closedBall (v₀,y) b→ε*x 0=ρ→
 c30rTod6EveryOriginalBaseNormalOfThisActualFiniteMeridianHasSmallLapse Qe X μ ν κ ε y (s n) (h n) x η


set_option pp.universes true in
#check @c30rTod6TheActualClosedParameterMeridianOfNativeRootsPaysItsOwnUniformFixedRadiusLapse
set_option pp.universes true in
#check @c30rTod6EveryRegisteredSmoothPhysicalMeridianGraphHasTheFixedSphereLapseOfItsOwnNativeRoot

theorem c30rTod6_any_named_genuine_maximal_roof_of_the_registered_native_solutions_itself_has_the_same_event_every_smooth_tangent_and_all_late_fixed_sphere_base_lapses
 (Qe:ActualNormalizedErnstPotentials H)(N:RestActualOriginalPhysicalEndReceipt H τ)
 (e:OpenPartialHomeomorph (C30RBase H) (ℝ×Y))(k:OpenPartialHomeomorph Y Ω)(act:StationaryFlow Y)
 (X:E→M)(κ μ ν B σ lo:ℝ)(y:Ω)(v₀:ℝ)(inside:y∈k.target)
 (scalar:c30rTod6TheActualClosedParameterMeridianOfNativeRootsPaysItsOwnUniformFixedRadiusLapse.{uT,_,_,_} Qe N e k act X κ μ ν B σ lo y v₀):
 c30rTod6EveryRegisteredSmoothPhysicalMeridianGraphHasTheFixedSphereLapseOfItsOwnNativeRoot.{uT,_,_,_} Qe N e k act X κ μ ν B σ lo y v₀:=by
 classical
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 obtain ⟨eps,epp,choose⟩:=scalar
 refine ⟨eps,epp,?_⟩
 intro ε he q f Dpos η buffer pp bp
 obtain ⟨b,w,bv,wv,wb,price⟩:=choose ε he η buffer pp bp
 obtain ⟨c,d,cp,cb,dp,dw,latePage⟩:=c30rTod6_one_smaller_original_angular_and_depth_neighbourhood_keeps_the_germs_of_every_fixed_positive_sphere_on_the_same_original_page_of_all_late_fillings k y inside v₀ lo b w bv wv
 refine ⟨c,d,cp,dp,dw.trans_lt wb,?_⟩
 intro T _ _ _ _ A D P δ s levels cuts sb ds grows u sm pr zr lor U retained fields roofs h law
 obtain ⟨v,fiber,events,priceV⟩:=price A D P δ s levels cuts sb ds grows u sm pr zr lor retained fields roofs
 have same(n:ℕ):EqOn (h n) (v n) (U n):=by
   intro x hx
   exact ((fiber n x hx).2 (h n x)).mp ((law n x hx (h n x)).mpr rfl)
 refine ⟨?_,?_,?_⟩
 · intro n
   obtain ⟨u₀,hs₀,read₀⟩:=roofs n
   refine ⟨hs₀.congr ?_,?_⟩
   · intro x hx
     exact ((read₀ x hx).2 (h n x)).mp ((law n x hx (h n x)).mpr rfl)
   · intro x hx
     rw [same n hx]
     exact (fiber n x hx).1
 · intro n x hx xu
   change (N.product (u n (P n (q (x,h n x))),q (x,h n x))).val=X (f (actualAxisRepack.symm (h n x,x)))
   rw [same n xu]
   exact events n x hx xu
 · intro ρ hρ
   filter_upwards [priceV ρ ⟨hρ.1,hρ.2.trans dw⟩,latePage ε cuts s grows ρ hρ] with n ok page
   intro x hx eq
   have xu:x∈U n:=page x hx eq
   have germ:h n=ᶠ[𝓝 x]v n:=Filter.eventually_of_mem ((U n).isOpen.mem_nhds xu) (fun _ h'=>same n h')
   apply (c30rTod6_the_physical_unit_normal_lapse_on_its_actual_meridian_depends_only_on_the_height_germ_and_keeps_the_very_same_original_event_and_all_three_tangents Qe X μ ν κ ε he.1 y (s n) (h n) (v n) x η germ).mpr
   exact ok x ((Metric.closedBall_subset_closedBall cb) hx) eq
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_any_named_genuine_maximal_roof_of_the_registered_native_solutions_itself_has_the_same_event_every_smooth_tangent_and_all_late_fixed_sphere_base_lapses
