import C30RTod6EveryAngleOfOneCompactOriginalFiniteEndReceptionHasItsUniformMeasuredPhysicalTiltForAllTheGenuineLateSharpFillingsOnTheVerySameNativePage
import C30RTod6TheWholeGenuineCompactAngularCarrierAdmitsOnePhysicalScaleThenOneLateCutForAllItsMovingCentresWithoutInterchangingThoseTwoLimits
import C30RTod6OneFiniteAtlasControlsTheActualGraphInEveryAngularRoomOfTheEntirePositiveGravityRimInTheOriginalCanonicalMetricFamily
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric ContinuousLinearMap Matrix ClassificationInput WedgeEdge TopologicalSpace Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford
open scoped Topology BigOperators ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E"=>SpaceTimeModel
local notation "V"=>SpaceModel
local notation "Ω"=>(ℝ×ℝ)
local notation "I₂"=>𝓘(ℝ,Ω)
local notation "PC"=>(RModel.prod I₂)
variable {M S I J:Type*}[TopologicalSpace M][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 [ChartedSpace E M][IsManifold STModel ∞ M][TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}[Fintype I]{Y:I→Type*}[∀i,TopologicalSpace (Y i)]
local notation "Q"=>C30RBase H

variable {C:Type*}[TopologicalSpace C][CompactSpace C]
/-- At the physical end this records one finite angular book, one observer bound and a genuinely common late cutoff at each small radius on all pages, not pointwise or separately chosen subsequences. -/
def C30RTod6OneWholePhysicalPositiveAngularBodyPaysTheActualSolvedCutObserver
 (J:Type*)(N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(i:I)(mark:Y i≃ₜC)(θ:C→OpenPartialHomeomorph C Ω)
 (Xw:C→E→M)(near:C→Set C)(act:StationaryFlow (Y i))(κ μ η B b₀ σ:ℝ)(cuts:ℕ→ℝ):Prop:=
 let k:=fun j:C=>mark.toOpenPartialHomeomorph.trans (θ j)
 ∃R>0,∃m≥1,∃L:Finset C,∃pick:C→C,∃U:C→Opens C,∃D:C→Set Ω,∃A:C→ℝ,
 (∀p,p∈U p ∧ IsCompact (D p) ∧ 0<A p ∧ (∀x∈U p,x∈near (pick p) ∧ θ (pick p) x∈D p)) ∧
 (∀x,∃p∈L,x∈U p) ∧
 ∃δ>0,∀ε∈Ioc (0:ℝ) δ,∃N₀:ℕ,∀n≥N₀,∀p∈L,
 C30RTod6OneActualPositiveCutOwnsAllItsPhysicalMovingAngularObservations J N Qe e i (k (pick p)) act (Xw (pick p)) κ μ η B b₀ σ R (A p) m ε (cuts n) (D p)

/-- The original angular carrier is covered before choosing the measured positive radius. Every sufficiently late actual cofinal cut at that radius, every native maximal zero on it and every original marked angle have the same central tilt bound. The chosen chart is tied to the real normal/angle writer by mark, including for non-attained mixed endpoints. -/
theorem c30rTod6_the_actual_compact_positive_gravity_end_has_a_single_measured_tilt_and_one_cut_after_each_scale_for_every_original_angle_of_every_genuine_solved_deformation_via_its_own_finite_receiving_atlas
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(a:I→ℝ)
 (targets:∀i,(e i).target=Ioi (a i)×ˢ(univ:Set (Y i)))
 (disj:Pairwise (fun i j=>Disjoint (e i).source (e j).source))
 (i:I)[ChartedSpace Ω (Y i)][IsManifold I₂ ∞ (Y i)](l κ:ℝ)(kp:0<κ)
 (X₀:C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))(phase:C30RTod5ActualCommonCapAngularPhase X₀)
 (travel:C30RTod5ActualOldInnerPhysicalTravel N (e i) l κ X₀ phase)
 (gap:∀q:Q,c30rOriginalF H (N.product (0,q)).val<1):
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 ContMDiffOn PC CutModel ∞ (e i).symm (e i).target →
 ∀(mark:Y i≃ₜC)(θ:C→OpenPartialHomeomorph C Ω)(Xw:C→E→M)(g:C→ℝ→Cov2)(O:C→Opens E)(near:C→Set C),
 let k:=fun j:C=>mark.toOpenPartialHomeomorph.trans (θ j)
 (∀j,ContMDiffOn I₂ I₂ ∞ (k j).symm (k j).target)→
 (∀j,near j⊆(θ j).source)→
 ∀(B b₀ μ η σ:ℝ),0≤B→σ^2=1→
 c30rTod6ThisActualCompactFiniteGravityEndHasOneUniformCentralSlopePrice H Qe θ Xw g O near κ μ η B→
 let act:=c30rTod6NativeFiniteClockPhase phase.action phase.ang σ
 (∀j:C,∀D:Set Ω,IsCompact D→(∀y∈D,∃p∈near j,θ j p=y)→
  ∀Z:Set E,IsCompact Z→(∀z∈Z,0<axisRead 1 z)→
  ∃e₀>0,∃Ym:Opens Ω,∃Wm:Opens E,D⊆Ym ∧ Z⊆Wm ∧ ∀y∈Ym,∀ε∈Ioc (0:ℝ) e₀,∀z∈Wm,
  let t:=axisRead 0 z;let r:=c30rTod5FiniteZoomMaterialRadius ε z;let m:=c30rTod5FiniteZoomMaterialAngle y ε z
  let f:=c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ η κ z
  (N.product (σ*t,(e i).symm (-Real.log r,act.eval (-t) ((k j).symm m)))).val=Xw j f ∧
    ∀s:ℝ,IsUnit (c30rTod6OriginalPhysicalPositiveZoom (Xw j) (c30rGlobalSharpTensor Qe s) μ η κ ε y z).det→MDifferentiableAt STModel STModel (Xw j) f)→
 ∀(cuts:ℕ→ℝ),Tendsto cuts atTop atTop→C30RTod6OneWholePhysicalPositiveAngularBodyPaysTheActualSolvedCutObserver J N Qe e i mark θ Xw near act κ μ η B b₀ σ cuts:=by
 classical
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 intro smooth mark θ Xw g O near k ki src B b₀ μ η σ bp ss book act events cuts grows
 let cr:=(2*κ)⁻¹
 let R:=1+(2*B+2)/cr
 obtain ⟨fin,V₀,d,dp,t,tp,m,mp,ca,shape,cover,data⟩:=book
 let A₀:=fun j:C=>1+(2*B+2)/(ca j)
 have rp:0<R:=by dsimp [R,cr];positivity
 have ap(j:C):0<A₀ j:=by have pc:= (shape j).1;dsimp [A₀];positivity
 let ok:=fun (j:C)(D:Set Ω)(ε:ℝ)(n:ℕ)=>
   C30RTod6OneActualPositiveCutOwnsAllItsPhysicalMovingAngularObservations J N Qe e i (k j) act (Xw j) κ μ η B b₀ σ R (A₀ j) m ε (cuts n) D
 have all(j:C)(hj:j∈fin)(D:Set Ω)(dc:IsCompact D)(feet:∀y∈D,∃p∈V₀ j,θ j p=y):
    ∃δ>0,∀ε∈Ioc (0:ℝ) δ,∃N₀:ℕ,∀n≥N₀,ok j D ε n:=by
   have inward(x:C)(hx:x∈V₀ j):x∈near j:=(shape j).2.2.2 hx
   have inK:D⊆(k j).target:=by
     intro y hy;obtain ⟨x,hx,same⟩:=feet y hy
     have yt:y∈(θ j).target:=same ▸ (θ j).map_source (src _ (inward x hx))
     exact ⟨yt,Set.mem_univ _⟩
   let Z:=c30rTod5ClosedRectangularPhysicalComparisonBox B R (A₀ j)
   let φ:=c30rTod5TrueRectangularLogWallClock cr (ca j) (B+1)
   obtain ⟨a₁,b₁,c₁,L₁,_,_,_,_,_,_,get⟩:=data j hj
   apply c30rTod6_all_actual_moving_angular_centres_in_one_original_reception_have_one_central_physical_tilt_bound_on_the_same_registered_positive_filling_with_a_single_scale_range_and_cutoff
       N Qe e a targets disj i l κ kp X₀ phase travel gap smooth (k j) (ki j) D dc inK B b₀ σ ss (Xw j) μ η R (A₀ j) m d rp (ap j) mp dp _ _ cuts grows
   · intro y hy ε he Z'
     obtain ⟨x,hx,eq⟩:=feet y hy
     obtain ⟨room,price⟩:=get x hx ε he
     subst y
     obtain ⟨Wg,zw,_,allGeo⟩:=room
     refine ⟨⟨Wg,zw,?_⟩,?_⟩
     · intro s hs G
       obtain ⟨slots,_,point⟩:=allGeo s hs
       exact ⟨slots,fun z hz=>⟨(point z hz).1,(point z hz).2.1,(point z hz).2.2.1⟩⟩
     · intro s hs G
       obtain ⟨prices,tilt⟩:=price s hs
       exact ⟨fun z hz=>(prices z hz).1.1.trans_lt (neg_lt_zero.mpr tp),tilt⟩
   · exact events j D dc (fun y hy=>by obtain ⟨p,hp,yp⟩:=feet y hy;exact ⟨p,inward p hp,yp⟩)
 obtain ⟨L,pick,U,D,info,cl,δ,positive,paid⟩:=c30rTod6_a_finite_original_angular_book_with_eventually_uniform_cuts_on_its_compact_true_feet_has_one_common_physical_scale_and_one_late_cut_for_every_original_angle
    fin θ V₀ (fun j=>(shape j).2.1) (fun j=>(shape j).2.2.2.trans (src j)) cover ok all
 refine ⟨R,rp,m,mp,L,pick,U,D,fun p=>A₀ (pick p),?_,cl,δ,positive,paid⟩
 intro p
 have h:=info p
 exact ⟨h.2.1,h.2.2.1,ap _,fun x hx=>⟨(shape _).2.2.2 ((h.2.2.2.1 x hx).1),(h.2.2.2.1 x hx).2⟩⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_compact_positive_gravity_end_has_a_single_measured_tilt_and_one_cut_after_each_scale_for_every_original_angle_of_every_genuine_solved_deformation_via_its_own_finite_receiving_atlas
