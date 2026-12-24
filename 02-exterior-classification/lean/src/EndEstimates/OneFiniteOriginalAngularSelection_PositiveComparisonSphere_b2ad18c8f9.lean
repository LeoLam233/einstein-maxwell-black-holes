import C30RTod6EveryTrueOrdinaryOrMarkedMixedPositiveEndPaysItsOwnOriginalWholeCompactAngularBookOfFixedRadiusLapsesWithBothBaseNormalSigns
import C30RTod6TheSameSmallJointRimOfEveryFixedPositiveMeridianStaysOnTheLiteralRetainedOpenPageAndInsideItsActualFourDimensionalComparisonChamber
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



theorem c30rTod6_the_original_finite_angular_selection_sees_all_its_fixed_positive_spheres_in_the_same_genuine_punctured_chamber_and_on_the_same_retained_native_solution
 [CompactSpace Y](Qe:ActualNormalizedErnstPotentials H)(N:RestActualOriginalPhysicalEndReceipt H τ)
 (e:OpenPartialHomeomorph (C30RBase H) (ℝ×Y))(act:StationaryFlow Y)
 (k:↥I₀×Y→OpenPartialHomeomorph Y Ω)(X:↥I₀×Y→E→M)(κ μ ν B σ lo:ℝ)
 (atCentre:∀i:↥I₀×Y,i.2∈(k i).source)
 (book:c30rTod6TheSameOriginalPositiveEndSuppliesItsParametricAngularProofBook.{uT,_,_,_} Qe N e act k X κ μ ν B σ lo)
 (η buffer:ℝ)(pp:0<η)(buf:0<buffer):
 ∃(J:Finset (↥I₀×Y))(ε c:↥I₀×Y→ℝ)(width:ℝ),0<width ∧ width<buffer ∧
 (∀i∈J,0<ε i ∧ 0<c i ∧ ∃b w:ℝ,c i≤b ∧ width≤w ∧
 c30rTod6ThisActualFixedPositiveComparisonSphereAppliesToAllNativeCompactRootData.{uT,_,_,_} Qe N e (k i) act (X i) κ μ ν B σ lo ((k i) i.2) i.1.val (ε i) η b w ∧
 ∀cuts s:ℕ→ℝ,Tendsto cuts atTop atTop→∀ρ∈Ioc (0:ℝ) width,∀ᶠ n in atTop,∀x:V,
 (s n,(((k i) i.2).1+ε i*x 1,((k i) i.2).2+ε i*x 2))∈closedBall (i.1.val,(k i) i.2) (c i)→ε i*x 0=ρ→
 x∈ball (0:V) 1∩{x|0<x 0} ∧ x∈c30rTod6EntireOriginalMovingAnnulus (k i) ((k i) i.2) (ε i) (cuts n) lo) ∧
 (∀s∈I₀,∀y:Y,∃i∈J,y∈(k i).source ∧ (s,(k i) y)∈closedBall (i.1.val,(k i) i.2) (c i)):=by
 classical
 let Z:=↥I₀×Y
 have pick(i:Z):∃ε b w c r:ℝ,0<ε ∧ 0<c ∧ c≤b ∧ 0<r ∧ r≤w ∧
   c30rTod6ThisActualFixedPositiveComparisonSphereAppliesToAllNativeCompactRootData.{uT,_,_,_} Qe N e (k i) act (X i) κ μ ν B σ lo ((k i) i.2) i.1.val ε η b w ∧
   ∀cuts s:ℕ→ℝ,Tendsto cuts atTop atTop→∀ρ∈Ioc (0:ℝ) r,∀ᶠ n in atTop,∀x:V,
   (s n,(((k i) i.2).1+ε*x 1,((k i) i.2).2+ε*x 2))∈closedBall (i.1.val,(k i) i.2) c→ε*x 0=ρ→
   x∈ball (0:V) 1∩{x|0<x 0} ∧ x∈c30rTod6EntireOriginalMovingAnnulus (k i) ((k i) i.2) ε (cuts n) lo:=by
  obtain ⟨ε,ep,localRead⟩:=book.1 i
  obtain ⟨b,w,bp,wp,_,pr⟩:=localRead ε ⟨ep,le_rfl⟩ η buffer pp buf
  obtain ⟨c,r,cp,cb,rp,rw',inside⟩:=c30rTod6_the_same_fixed_comparison_sphere_on_all_late_physical_cuts_lies_simultaneously_in_its_normalized_punctured_ball_and_in_its_own_true_open_page (k i) ((k i) i.2) ((k i).map_source (atCentre i)) i.1.val lo ε b w ep bp wp
  exact ⟨ε,b,w,c,r,ep,cp,cb,rp,rw',pr,inside⟩
 choose ε b w c r ep cp cb rp rw' pr inside using pick
 let coord:=fun (i q:Z)=>(q.1.val,(k i) q.2)
 let room:=fun i:Z=>{q:Z|q.2∈(k i).source ∧ coord i q∈ball (coord i i) (c i)}
 have near(i:Z):room i∈𝓝 i:=by
  have src:∀ᶠ q:Z in 𝓝 i,q.2∈(k i).source:=
   continuous_snd.continuousAt.tendsto.eventually ((k i).open_source.mem_nhds (atCentre i))
  have cc:ContinuousAt (coord i) i:=(continuous_subtype_val.comp continuous_fst).continuousAt.prodMk (((k i).continuousAt (atCentre i)).comp continuous_snd.continuousAt)
  exact src.and (cc.tendsto.eventually (isOpen_ball.mem_nhds (mem_ball_self (cp i))))
 choose U sub op atpoint using fun i:Z=>mem_nhds_iff.mp (near i)
 obtain ⟨J,cover⟩:=isCompact_univ.elim_finite_subcover U op (fun j _=>mem_iUnion.mpr ⟨j,atpoint j⟩)
 have getMin (T:Finset Z):∃r₀>0,r₀<buffer ∧ ∀i∈T,r₀≤r i:=by
  induction T using Finset.induction_on with
  | empty=>exact ⟨buffer/2,half_pos buf,half_lt_self buf,by simp⟩
  | @insert i T _ ih=>
    obtain ⟨q,qp,qb,ql⟩:=ih
    refine ⟨min q (r i),lt_min qp (rp i),(min_le_left _ _).trans_lt qb,?_⟩
    intro j hj;rcases Finset.mem_insert.mp hj with rfl|ht
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (ql j ht)
 obtain ⟨width,wp,wb,wsmall⟩:=getMin J
 refine ⟨J,ε,c,width,wp,wb,?_,?_⟩
 · intro i hi
   refine ⟨ep i,cp i,b i,w i,cb i,(wsmall i hi).trans (rw' i),pr i,?_⟩
   intro cuts s grow ρ hρ
   exact inside i cuts s grow ρ ⟨hρ.1,hρ.2.trans (wsmall i hi)⟩
 · intro s hs y
   let q:Z:=(⟨s,hs⟩,y)
   obtain ⟨i,hi,hit⟩:=mem_iUnion₂.mp (cover (mem_univ q))
   obtain ⟨inK,ii⟩:=sub i hit
   exact ⟨i,hi,inK,ball_subset_closedBall ii⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_original_finite_angular_selection_sees_all_its_fixed_positive_spheres_in_the_same_genuine_punctured_chamber_and_on_the_same_retained_native_solution
