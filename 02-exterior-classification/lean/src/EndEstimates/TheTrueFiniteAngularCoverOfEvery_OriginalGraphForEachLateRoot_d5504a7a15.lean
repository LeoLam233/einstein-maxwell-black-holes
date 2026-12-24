import C30RTod6TheSameLiteralPositiveRoofHasOneTrueOpenSpacetimeFlightItsNativeMetricAndAStrictMaterialClockOnTheActualMovingAngularBox
import C30RTod6AllThreeGenuinePhysicalPositiveGravityEndTypesRegisterEveryMovingAngularPointOfTheirActualLateMaximalDeformationsWithOneBoundAndOneCommonCutoff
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
def C30RTod6TheTrueWholePositiveRimMeasuresItsOwnActualRegisteredNativeRootAndMaterialClockOnACommonFiniteCover
 (J:Type*)(N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(i:I)(mark:Y i≃ₜC)(θ:C→OpenPartialHomeomorph C Ω)
 (Xw:C→E→M)(near:C→Set C)(act:StationaryFlow (Y i))(κ μ η B b₀ σ:ℝ)(cuts:ℕ→ℝ):Prop:=
 let k:=fun j:C=>mark.toOpenPartialHomeomorph.trans (θ j)
 ∃R>0,∃m≥1,∃L:Finset C,∃pick:C→C,∃U:C→Opens C,∃D:C→Set Ω,∃A:C→ℝ,
 (∀p,p∈U p ∧ IsCompact (D p) ∧ 0<A p ∧ (∀x∈U p,x∈near (pick p) ∧ θ (pick p) x∈D p)) ∧
 (∀x,∃p∈L,x∈U p) ∧
 ∃δ>0,∀ε∈Ioc (0:ℝ) δ,∃N₀:ℕ,∀n≥N₀,∀p∈L,
 C30RTod6TheSameActualFillingRoofHasItsRealOpenMaterialObserverAndUncutPhysicalRegister J N Qe e i (k (pick p)) act (Xw (pick p)) κ μ η B b₀ σ R (A p) m ε (cuts n) (D p)

/-- The original angular carrier is covered before choosing the measured positive radius. Every sufficiently late actual cofinal cut at that radius, every native maximal zero on it and every original marked angle have the same central tilt bound. The chosen chart is tied to the real normal/angle writer by mark, including for non-attained mixed endpoints. -/
theorem c30rTod6_the_same_genuine_receiving_atlas_puts_the_actual_spacetime_clock_and_the_literal_native_root_in_one_common_material_angular_estimate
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
 ∀(cuts:ℕ→ℝ),Tendsto cuts atTop atTop→C30RTod6TheTrueWholePositiveRimMeasuresItsOwnActualRegisteredNativeRootAndMaterialClockOnACommonFiniteCover J N Qe e i mark θ Xw near act κ μ η B b₀ σ cuts:=by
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
   C30RTod6TheSameActualFillingRoofHasItsRealOpenMaterialObserverAndUncutPhysicalRegister J N Qe e i (k j) act (Xw j) κ μ η B b₀ σ R (A₀ j) m ε (cuts n) D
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
   apply c30rTod6_all_angular_centres_in_one_true_late_finite_end_page_measure_the_same_real_root_and_own_its_native_metric_four_flight_and_timelike_material_clock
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
       exact ⟨fun z hz=>⟨(prices z hz).1.1.trans_lt (neg_lt_zero.mpr tp),(prices z hz).1.2.trans_lt (neg_lt_zero.mpr tp)⟩,tilt⟩
   · exact events j D dc (fun y hy=>by obtain ⟨p,hp,yp⟩:=feet y hy;exact ⟨p,inward p hp,yp⟩)
 obtain ⟨L,pick,U,D,info,cl,δ,positive,paid⟩:=c30rTod6_a_finite_original_angular_book_with_eventually_uniform_cuts_on_its_compact_true_feet_has_one_common_physical_scale_and_one_late_cut_for_every_original_angle
    fin θ V₀ (fun j=>(shape j).2.1) (fun j=>(shape j).2.2.2.trans (src j)) cover ok all
 refine ⟨R,rp,m,mp,L,pick,U,D,fun p=>A₀ (pick p),?_,cl,δ,positive,paid⟩
 intro p
 have h:=info p
 exact ⟨h.2.1,h.2.2.1,ap _,fun x hx=>⟨(shape _).2.2.2 ((h.2.2.2.1 x hx).1),(h.2.2.2.1 x hx).2⟩⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_same_genuine_receiving_atlas_puts_the_actual_spacetime_clock_and_the_literal_native_root_in_one_common_material_angular_estimate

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

/-- For the original ordinary Gaussian arm both hypotheses of the physical cover, including its literal signed clock and space-time tensor readings, come from the actual normalized writer itself. No comparison observer or choice made on another chart is supplied. -/
theorem c30rTod6_the_ordinary_positive_gaussian_roster_feeds_the_literal_finite_window_and_its_actual_native_clock_to_each_solved_spacetime_normal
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
 ∀[CompactSpace (Y i)](J₀:ℝ→ℝ×Y i→M)(T η σ:ℝ)(P:StationaryFlow (Y i)),0<η→σ^2=1→phase.action=P→phase.ang=σ→
 (∀r∈Ioo (0:ℝ) η,∀v:ℝ×Y i,∀t:ℝ,H.flow.eval t (J₀ r v)=J₀ r (v.1+σ*t,P.eval (σ*t) v.2))→
 (∀s>l,∀y,(N.product (0,(e i).symm (s,y))).val=J₀ ((κ/2)*Real.exp (-s)^2) (-((2*s-Real.log (κ/2))/(2*κ)),y))→
 ∀(A:∀c:Y i,ActualNativeGaussianFermiWriter H J₀ κ T c)(W:∀c:Y i,OriginalCountedSignedSharpOrdinaryRoom Qe N (A c)),
 ∀(B b₀:ℝ),0≤B→∀(cuts:ℕ→ℝ),Tendsto cuts atTop atTop→
 let μ:=Real.sqrt (κ/2)
 C30RTod6TheTrueWholePositiveRimMeasuresItsOwnActualRegisteredNativeRootAndMaterialClockOnACommonFiniteCover J N Qe e i (Homeomorph.refl (Y i)) (chartAt Ω) (actualArmSpacetimeRead J₀ κ) (fun c=>(W c).near) (c30rTod6NativeFiniteClockPhase phase.action phase.ang σ) κ μ μ⁻¹ B b₀ σ cuts:=by
 classical
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 intro es _ J₀ T η σ P ep ss ps rs flight event A W B b₀ bp cuts grows μ
 have mp:0<μ:=Real.sqrt_pos.2 (by positivity)
 let k:=fun j:Y i=>(Homeomorph.refl (Y i)).toOpenPartialHomeomorph.trans (chartAt Ω j)
 have kinv(j:Y i):ContMDiffOn I₂ I₂ ∞ (k j).symm (k j).target:=by
   have pro:ContMDiffOn I₂ I₂ ∞ (chartAt Ω j).symm (chartAt Ω j).target:=contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I:=I₂) (n:=∞) (chart_mem_atlas Ω j))
   exact pro.mono (fun z hz=>hz.1)
 have same(t:ℝ)(a:Y i):(c30rTod6NativeFiniteClockPhase phase.action phase.ang σ).eval t a=P.eval t a:=by
   change phase.action.eval (phase.ang*(σ*t)) a=P.eval t a
   rw [ps,rs,←mul_assoc,←sq,ss,one_mul]
 apply c30rTod6_the_same_genuine_receiving_atlas_puts_the_actual_spacetime_clock_and_the_literal_native_root_in_one_common_material_angular_estimate
     N Qe e a targets disj i l κ kp X₀ phase travel gap es (Homeomorph.refl (Y i)) (chartAt Ω) (actualArmSpacetimeRead J₀ κ) (fun c=>(W c).g) (fun c=>(W c).O) (fun c=>(W c).near) kinv (fun c=>(W c).chart) B b₀ μ μ⁻¹ σ bp ss _ _ cuts grows
 · exact c30rTod6_the_original_ordinary_finite_body_has_one_finite_cover_for_all_its_positive_radii_and_all_canonical_metrics_on_its_genuine_graph Qe N A W μ μ⁻¹ B mp (inv_pos.mpr mp) kp bp
 · intro j D dc feet Z zc pos
   have td:D⊆(chartAt Ω j).target:=by
     intro y hy;obtain ⟨x,hx,rfl⟩:=feet y hy;exact (chartAt Ω j).map_source ((W j).chart hx)
   obtain ⟨d,dp,V₀,W₀,inside,zw,read⟩:=c30rTod6_all_centres_of_a_compact_original_ordinary_angular_patch_share_one_physical_four_box_and_one_positive_scale_for_the_identical_clock_and_tensor_writer N Qe (e i) J₀ P κ σ l η kp ep ss flight event j D dc td Z zc pos
   refine ⟨d,dp,V₀,W₀,inside,zw,?_⟩
   intro y hy ε he z hz t r m f
   have out:=read y hy ε he z hz
   refine ⟨?_,out.2⟩
   rw [same]
   exact out.1

/-- Every genuinely marked mixed end, including a partially missing corner, pays the same uniform estimate on its original carrier. The radial boost flight and mark are the supplied original action; the foot of the signed tensor room is carried into the same raw receiving room at zero radius before both moving variables are chosen. -/
theorem c30rTod6_the_true_original_marked_mixed_positive_ends_supply_the_same_spacetime_flight_and_actual_normal_comparison_on_every_late_physical_angular_page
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
 ∀{C:Type*}[TopologicalSpace C][CompactSpace C](mark:Y i≃ₜC)(J₀:Ω×C→M)(η:ℝ)(P:StationaryFlow (Y i)),0<η→phase.action=P→phase.ang=1→
 (∀r∈Ioo (0:ℝ) η,∀t w,(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η→
   H.flow.eval t (J₀ ((r,r),mark w))=J₀ ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (P.eval t w)))→
 (∀s>l,∀y,(N.product (0,(e i).symm (s,y))).val=J₀ ((Real.exp (-s),Real.exp (-s)),mark y))→
 ∀(A:∀c:C,OriginalCountedPhysicalRindlerPatch H J₀ κ c)(W:∀c:C,OriginalCountedSignedSharpRindlerRoom Qe N (A c)),
 (∀c,let k:=mark.toOpenPartialHomeomorph.trans (A c).θ;ContMDiffOn I₂ I₂ ∞ k.symm k.target)→
 ∀(B b₀:ℝ),0≤B→∀(cuts:ℕ→ℝ),Tendsto cuts atTop atTop→
 C30RTod6TheTrueWholePositiveRimMeasuresItsOwnActualRegisteredNativeRootAndMaterialClockOnACommonFiniteCover J N Qe e i mark (fun c=>(A c).θ) (fun c=>(A c).X) (fun c=>(W c).near) (c30rTod6NativeFiniteClockPhase phase.action phase.ang 1) κ 1 1 B b₀ 1 cuts:=by
 classical
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 intro es C _ _ mark J₀ η P ep ps rs flight event A W kinv B b₀ bp cuts grows
 have same(t:ℝ)(a:Y i):(c30rTod6NativeFiniteClockPhase phase.action phase.ang 1).eval t a=P.eval t a:=by
   change phase.action.eval (phase.ang*(1*t)) a=P.eval t a
   rw [ps,rs,one_mul,one_mul]
 apply c30rTod6_the_same_genuine_receiving_atlas_puts_the_actual_spacetime_clock_and_the_literal_native_root_in_one_common_material_angular_estimate
    N Qe e a targets disj i l κ kp X₀ phase travel gap es mark (fun c=>(A c).θ) (fun c=>(A c).X) (fun c=>(W c).g) (fun c=>(W c).O) (fun c=>(W c).near) kinv (fun c=>(W c).chart) B b₀ 1 1 1 bp (by norm_num) _ _ cuts grows
 · exact c30rTod6_the_original_mixed_finite_body_has_one_finite_cover_for_all_its_positive_radii_and_all_canonical_metrics_on_its_genuine_graph Qe N A W 1 1 B zero_lt_one zero_lt_one kp bp
 · intro j D dc feet Z zc pos
   have td:D⊆(A j).θ.target:=by intro y hy;obtain ⟨x,hx,rfl⟩:=feet y hy;exact (A j).θ.map_source ((W j).chart hx)
   have foot(y:Ω)(hy:y∈D):c30rTod5LiftArmScreen y∈(A j).O:=by
     obtain ⟨x,hx,eq⟩:=feet y hy
     apply (W j).domain
     rw [←eq]
     change c30rTod5LiftArmScreen ((A j).θ x) ∈ (W j).O
     have hin :=(W j).inside _ ((W j).cast_foot x hx) 0 ⟨le_rfl,(W j).pos.le⟩
     rw [zero_smul,add_zero] at hin
     exact hin
   obtain ⟨d,dp,V₀,W₀,inside,zw,read⟩:=c30rTod6_every_compact_set_of_true_mixed_receiving_angles_on_one_genuine_signed_patch_shares_the_same_physical_four_box_and_small_scale_for_its_marked_clock_and_tensor_writer N Qe (e i) mark J₀ κ η l ep P flight event j (A j) D dc td foot Z zc pos
   refine ⟨d,dp,V₀,W₀,inside,zw,?_⟩
   intro y hy ε he z hz t r m f
   have out:=read y hy ε he z hz
   refine ⟨?_,out.2⟩
   rw [same,one_mul]
   exact out.1
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_ordinary_positive_gaussian_roster_feeds_the_literal_finite_window_and_its_actual_native_clock_to_each_solved_spacetime_normal
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_true_original_marked_mixed_positive_ends_supply_the_same_spacetime_flight_and_actual_normal_comparison_on_every_late_physical_angular_page
