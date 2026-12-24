import C30RTod6TheSingleOriginalCompactBookOfEntirePositiveGravityAnglesPaysAllRecentredPhysicalRectanglesOnEveryBufferedNormalizedAnnulusAtOnceWithoutAnyChartOrScaleOwnershipAssumption
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ContinuousLinearMap ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinClifford
open TopologicalSpace
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S][TopologicalSpace C]

private theorem allStrictlyPositiveRecentersOfAClosedWindowHaveOneAndTheSameOriginalPageAndUnits
 (θ:OpenPartialHomeomorph C Ω)(V₀:Set C)(ov:IsOpen V₀)(sub:V₀⊆θ.source)
 (p:C)(hp:p∈V₀)(δ:ℝ)(dp:0<δ)(K:Set V)(kc:IsCompact K):
 ∃h>0,∀ε∈Ioc (0:ℝ) h,∀x∈K,0<x 0→ ε*x 0∈Ioc (0:ℝ) δ ∧
   ∃q∈V₀, θ q=θ p+ε • (x 1,x 2):=by
 let A:Set Ω:=θ.target∩θ.symm ⁻¹' V₀
 have oa:IsOpen A:=θ.symm.continuousOn.isOpen_inter_preimage θ.open_target ov
 have here:θ p∈A:=⟨θ.map_source (sub hp),by change θ.symm (θ p)∈V₀;rw [θ.left_inv (sub hp)];exact hp⟩
 let f:V×ℝ→ℝ×Ω:=fun q=>(q.2*(q.1 0),θ p+q.2 • (q.1 1,q.1 2))
 have qj(i:Ix3):Continuous (fun q:V×ℝ=>q.1 i):=(PiLp.continuous_apply 2 (fun _:Ix3=>ℝ) i).comp continuous_fst
 have fc:Continuous f:=(continuous_snd.mul (qj 0)).prodMk
   (continuous_const.add (continuous_snd.smul ((qj 1).prodMk (qj 2))))
 let Z:Set (V×ℝ):=f ⁻¹' (Iio δ×ˢA)
 have oz:IsOpen Z:=(isOpen_Iio.prod oa).preimage fc
 have ax:K×ˢ({0}:Set ℝ)⊆Z:=by
   rintro ⟨x,t⟩ ⟨_,ht⟩
   have tz:t=0:=Set.mem_singleton_iff.mp ht
   change t*x 0<δ ∧ θ p+t • (x 1,x 2)∈A
   rw [tz,zero_mul,zero_smul,add_zero]
   exact ⟨dp,here⟩
 obtain ⟨T,D,_,od,cover,point,both⟩:=generalized_tube_lemma kc (show IsCompact ({0}:Set ℝ) from isCompact_singleton) oz ax
 have zd:(0:ℝ)∈D:=point (Set.mem_singleton 0)
 obtain ⟨r,hr,br⟩:=Metric.mem_nhds_iff.mp (od.mem_nhds zd)
 refine ⟨r/2,half_pos hr,?_⟩
 intro ε he x hx xpos
 have ed:ε∈D:=br (show ε∈ball (0:ℝ) r by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos he.1];exact he.2.trans_lt (half_lt_self hr))
 have all:=both (show (x,ε)∈T×ˢD from ⟨cover hx,ed⟩)
 let y:=θ p+ε • (x 1,x 2)
 change ε*x 0<δ ∧ y∈A at all
 exact ⟨⟨mul_pos he.1 xpos,all.1.le⟩,θ.symm y,all.2.2,θ.right_inv all.2.1⟩

/-- Fix the physical unit ε once on a cap which may contain its zero face. Every strictly positive point in every buffered subannulus then reads the actual Lorentz geometry and true maximal angle in the original same marked spacetime. No positive lower bound for the radii in the cap is used to choose ε, and no event or chart is postulated on the missing face. -/
theorem c30rTod6_the_original_physical_finite_end_book_has_one_common_scale_for_the_positive_parts_of_all_moving_windows_inside_a_single_compact_angular_and_radial_cap_including_windows_approaching_its_zero_face
 (H:ClassificationInput (M:=M) (S:=S))(Q:ActualNormalizedErnstPotentials H)
 (θ:C→OpenPartialHomeomorph C Ω)(X:C→E→M)(g:C→ℝ→Cov2)(O:C→Opens E)(near:C→Set C)
 (κ μ ν B:ℝ)(src:∀i,near i⊆(θ i).source)
 (book:c30rTod6ThisActualCompactFiniteGravityEndHasOneUniformCentralSlopePrice H Q θ X g O near κ μ ν B):
 let cr:=(2*κ)⁻¹;let R:=1+(2*B+2)/cr
 ∃(I:Finset C)(V₀:C→Set C)(t m:ℝ)(ca:C→ℝ),0<t ∧ 1≤m ∧
 (∀i,0<ca i ∧ IsOpen (V₀ i) ∧ i∈V₀ i ∧ V₀ i⊆near i) ∧
 ∀p₀:C,∃i∈I,p₀∈V₀ i ∧
 let A:=1+(2*B+2)/(ca i)
 let Z:=c30rTod5ClosedRectangularPhysicalComparisonBox B R A
 let φ:=c30rTod5TrueRectangularLogWallClock cr (ca i) (B+1)
 ∃a b C₀ L:ℝ, 0<R ∧ 0<A ∧ 0≤a ∧ 0≤b ∧ 0≤C₀ ∧ 0<L ∧
 ∀K:Set V,IsCompact K→∃ε₀>0,∀ε∈Ioc (0:ℝ) ε₀,∀x∈K,0<x 0→
 let v:Ω:=(θ i) p₀+ε • (x 1,x 2)
 let scale:=ε*x 0
 (∃q∈V₀ i,(θ i) q=v) ∧
 c30rTod6FixedOriginalTrueFiniteEndOpenGeometry H Q (X i) (g i) (O i) κ μ ν scale v Z φ ∧
 ∀s∈Icc (0:ℝ) 1,let G:=c30rTod6OriginalPhysicalPositiveZoom (X i) (c30rGlobalSharpTensor Q s) μ ν κ scale v
 (∀z∈Z,(G z 0 0≤ -t ∧ (G z)⁻¹ 0 0≤ -t) ∧ C30RLead14OriginalWeightedReserve G φ z a b C₀ L) ∧
 c30rTod6AHeightControlledFutureMaximalGraphHasBoundedPhysicalTimeAngle G B R A m:=by
 intro cr R
 obtain ⟨I,V₀,δ,dp,t,tp,m,mp,ca,win,cover,lights⟩:=book
 refine ⟨I,V₀,t,m,ca,tp,mp,win,?_⟩
 intro p₀
 obtain ⟨i,hi,pv⟩:=cover p₀
 refine ⟨i,hi,pv,?_⟩
 intro A Z φ
 obtain ⟨a,b,C₀,L,rp,ap,ap₀,bp,cp,lp,price⟩:=lights i hi
 refine ⟨a,b,C₀,L,rp,ap,ap₀,bp,cp,lp,?_⟩
 intro K kc
 obtain ⟨h,hp,real⟩:=allStrictlyPositiveRecentersOfAClosedWindowHaveOneAndTheSameOriginalPageAndUnits (θ i) (V₀ i) (win i).2.1 ((win i).2.2.2.trans (src i)) p₀ pv δ dp K kc
 refine ⟨h,hp,?_⟩
 intro ε hε x hx xpos v scale
 obtain ⟨hov,q,vi,id⟩:=real ε hε x hx xpos
 have atq:=price q vi scale hov
 change (θ i) q=v at id
 change c30rTod6FixedOriginalTrueFiniteEndOpenGeometry H Q (X i) (g i) (O i) κ μ ν scale ((θ i) q) Z φ ∧ _ at atq
 rw [id] at atq
 exact ⟨⟨q,vi,id⟩,atq⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_original_physical_finite_end_book_has_one_common_scale_for_the_positive_parts_of_all_moving_windows_inside_a_single_compact_angular_and_radial_cap_including_windows_approaching_its_zero_face
