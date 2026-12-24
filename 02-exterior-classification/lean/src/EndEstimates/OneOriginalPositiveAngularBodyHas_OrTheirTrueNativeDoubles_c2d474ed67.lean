import C30RTod6EveryPhysicalPositiveSphereMeasuresTheSameUniqueSmoothUncutHeightOfAnyRegisteredFamilyOfActualSharpFillingRootsBeforeChoosingItsTolerance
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



def c30rTod6ThisActualFixedPositiveComparisonSphereAppliesToAllNativeCompactRootData
 (Qe:ActualNormalizedErnstPotentials H)(N:RestActualOriginalPhysicalEndReceipt H τ)
 (e:OpenPartialHomeomorph (C30RBase H) (ℝ×Y))(k:OpenPartialHomeomorph Y Ω)(act:StationaryFlow Y)
 (X:E→M)(κ μ ν B σ lo:ℝ)(y:Ω)(v₀:ℝ)(ε η b width:ℝ):Prop:=
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 let q:=fun x:V×ℝ=>e.symm (-Real.log (ε*x.1 0),act.eval (-x.2) (k.symm (y+ε • (x.1 1,x.1 2))))
 let f:=fun z:E=>c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ z
 let Dpos:Set V:=ball (0:V) 1∩{x|0<x 0}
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


theorem c30rTod6_the_same_compact_original_positive_end_has_one_finite_actual_angular_cover_and_one_common_radius_before_any_of_its_compact_manifolds_metrics_or_maximal_roots_are_selected [CompactSpace Y]
 (Qe:ActualNormalizedErnstPotentials H)(N:RestActualOriginalPhysicalEndReceipt H τ)
 (e:OpenPartialHomeomorph (C30RBase H) (ℝ×Y))(act:StationaryFlow Y)
 (k:↥I₀×Y→OpenPartialHomeomorph Y Ω)(X:↥I₀×Y→E→M)(κ μ ν B σ lo:ℝ)
 (atCentre:∀i:↥I₀×Y,i.2∈(k i).source)
 (physical:∀i:↥I₀×Y,c30rTod6EveryRegisteredSmoothPhysicalMeridianGraphHasTheFixedSphereLapseOfItsOwnNativeRoot.{uT,_,_,_} Qe N e (k i) act (X i) κ μ ν B σ lo ((k i) i.2) i.1.val)
 (η buffer:ℝ)(pp:0<η)(buf:0<buffer):
 ∃(J:Finset (↥I₀×Y))(ε b d:↥I₀×Y→ℝ)(width:ℝ),
 0<width ∧ width<buffer ∧
 (∀i∈J,0<ε i ∧ 0<b i ∧ width≤d i ∧
   c30rTod6ThisActualFixedPositiveComparisonSphereAppliesToAllNativeCompactRootData.{uT,_,_,_} Qe N e (k i) act (X i) κ μ ν B σ lo ((k i) i.2) i.1.val (ε i) η (b i) (d i)) ∧
 (∀s∈I₀,∀y:Y,∃i∈J,y∈(k i).source ∧ (s,(k i) y)∈closedBall (i.1.val,(k i) i.2) (b i)):=by
 classical
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 let Z:=↥I₀×Y
 have sel(i:Z):∃ε b d:ℝ,0<ε ∧ 0<b ∧ 0<d ∧ d<buffer ∧
     c30rTod6ThisActualFixedPositiveComparisonSphereAppliesToAllNativeCompactRootData.{uT,_,_,_} Qe N e (k i) act (X i) κ μ ν B σ lo ((k i) i.2) i.1.val ε η b d:=by
   obtain ⟨ε,ep,price⟩:=physical i
   obtain ⟨b,d,bp,dp,db,all⟩:=price ε ⟨ep,le_rfl⟩ η buffer pp buf
   exact ⟨ε,b,d,ep,bp,dp,db,all⟩
 choose ε b d ep bp dp _db all using sel
 let coord:=fun (i q:Z)=>(q.1.val,(k i) q.2)
 let room:=fun i:Z=>{q:Z|q.2∈(k i).source ∧ coord i q∈ball (coord i i) (b i)}
 have near(i:Z):room i∈𝓝 i:=by
  have src:∀ᶠ q:Z in 𝓝 i,q.2∈(k i).source:=
   continuous_snd.continuousAt.tendsto.eventually ((k i).open_source.mem_nhds (atCentre i))
  have cc:ContinuousAt (coord i) i:=(continuous_subtype_val.comp continuous_fst).continuousAt.prodMk (((k i).continuousAt (atCentre i)).comp continuous_snd.continuousAt)
  exact src.and (cc.tendsto.eventually (isOpen_ball.mem_nhds (mem_ball_self (bp i))))
 choose U sub op atpoint using fun i:Z=>mem_nhds_iff.mp (near i)
 obtain ⟨J,cover⟩:=isCompact_univ.elim_finite_subcover U op (fun j _=>mem_iUnion.mpr ⟨j,atpoint j⟩)
 have getMin (T:Finset Z):∃r>0,r<buffer ∧ ∀i∈T,r≤d i:=by
  induction T using Finset.induction_on with
  | empty=>exact ⟨buffer/2,half_pos buf,half_lt_self buf,by simp⟩
  | @insert i T _ ih=>
    obtain ⟨q,qp,qb,ql⟩:=ih
    refine ⟨min q (d i),lt_min qp (dp i),(min_le_left _ _).trans_lt qb,?_⟩
    intro j hj;rcases Finset.mem_insert.mp hj with rfl|ht
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (ql j ht)
 obtain ⟨width,wp,wb,wsmall⟩:=getMin J
 refine ⟨J,ε,b,d,width,wp,wb,fun j hj=>⟨ep j,bp j,wsmall j hj,all j⟩,?_⟩
 intro s hs y
 let q:Z:=(⟨s,hs⟩,y)
 obtain ⟨i,hi,hit⟩:=mem_iUnion₂.mp (cover (mem_univ q))
 obtain ⟨inK,ii⟩:=sub i hit
 exact ⟨i,hi,inK,ball_subset_closedBall ii⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_same_compact_original_positive_end_has_one_finite_actual_angular_cover_and_one_common_radius_before_any_of_its_compact_manifolds_metrics_or_maximal_roots_are_selected
