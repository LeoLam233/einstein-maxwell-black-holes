import C30RTod6TheEntireCompactSupportOfTheActualMeasuredFillingAtlasAlreadyHasItsTrueTimelikeMetricRulerAtEveryStrictPositiveRadiusBeforeChoosingTheFilling
import C30RTod6BothOriginalSignedMaterialWritersHaveOneTrueOpenClockAndUnchangedPhysicalEventOnAllPositivePointsOfAnyCompactSupportEvenWhenItTouchesTheMissingRim
import C30RTod6TheGenuinePositiveNormalZoomOfTheOriginalRegularSpacetimeEventPaysItsOwnNonzeroDeterminantAndOpenSharpParameterChamberWithoutAnImmersionTest
import C30RTod6TheTrueCompactSharpExhaustionOfAPositivePhysicalEndSelectsOneSmoothPuncturedLimitAndTheSameOriginalSpacetimeGraphEventsAtEveryMovingAngularAndRadialCut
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

private theorem c30rTod6EveryCompactActualNativeHeightDomainAppearsAtOneCommonCutHB
 {Y:Type*}[TopologicalSpace Y](k:OpenPartialHomeomorph Y Ω)(y:Ω)(ε lo:ℝ)(cut:ℕ→ℝ)
 (t:Tendsto cut atTop atTop)(K:Set V)(kc:IsCompact K)
 (good:∀x∈K,0<ε*x 0 ∧ ε*x 0<Real.exp (-lo) ∧ y+ε • (x 1,x 2)∈k.target):
 ∀ᶠ n in atTop,K⊆c30rTod6EntireOriginalMovingAnnulus k y ε (cut n) lo:=by
 classical
 by_cases ne:K.Nonempty
 · let ρ:=fun x:V=>ε*x 0
   have c:Continuous ρ:=continuous_const.mul ((EuclideanSpace.proj 0:V→L[ℝ]ℝ).continuous)
   obtain ⟨p,hp,lb⟩:=kc.exists_isMinOn ne c.continuousOn
   have pos:0<ρ p:=(good p hp).1
   filter_upwards [t.eventually_gt_atTop (-Real.log (ρ p))] with n hn
   have price:Real.exp (-(cut n))<ρ p:=(Real.lt_log_iff_exp_lt pos).mp (by linarith only [hn])
   exact fun x hx=>⟨⟨price.trans_le (lb hx),(good x hx).2.1⟩,(good x hx).2.2⟩
 · rw [Set.not_nonempty_iff_eq_empty.mp ne];exact Filter.Eventually.of_forall (fun n=>empty_subset _)


/-- The two physical branches supply this single assertion: on all positive events
of a compact support the same original time, orbit and angular foot are read,
even when the closure of the support meets the missing face. -/
def c30rTod6TheOriginalPuncturedMaterialClockWorksOnEveryTruePositiveCompactSupport
 (H:ClassificationInput (M:=M) (S:=S))(N:RestActualOriginalPhysicalEndReceipt H τ)
 {Y:Type*}[TopologicalSpace Y](e:OpenPartialHomeomorph (C30RBase H) (ℝ×Y))(k:OpenPartialHomeomorph Y Ω)
 (act:StationaryFlow Y)(X:E→M)(raw:Opens E)(μ ν κ σ lo:ℝ)(y:Ω):Prop:=
 ∀K:Set E,IsCompact K→∃e₀>0,∃Z:Opens E,(K∩(axisRead 1) ⁻¹' Ioi (0:ℝ))⊆Z ∧
 ∀ε∈Ioc (0:ℝ) e₀,∀z∈Z,
 let t:=axisRead 0 z;let ρ:=c30rTod5FiniteZoomMaterialRadius ε z;let angle:=c30rTod5FiniteZoomMaterialAngle y ε z
 let f:=c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ z
 f∈c30rTod6GenuineTwoOpenPositiveAxes raw ∧ ρ∈Ioo (0:ℝ) (Real.exp (-lo)) ∧ angle∈k.target ∧
 (N.product (σ*t,e.symm (-Real.log ρ,act.eval (-t) (k.symm angle)))).val=X f

private theorem trueComponentsOfTheMaterialHeightOverTheNormalizedSpatialCapHQ (t:ℝ)(x:V):
 let z:=actualAxisRepack.symm (t,x)
 axisRead 0 z=t ∧ axisRead 1 z=x 0 ∧ axisRead 2 z=x 1 ∧ axisRead 3 z=x 2:=by
 intro z;obtain ⟨h₀,hs⟩:=c30rLead14_actualAxisRepack_symm_reads_all_slots (t,x)
 exact ⟨h₀,hs 0,hs 1,hs 2⟩

/-- The same true raw time and two null axes produce both the physical height
atlas for all compact solutions and the open cap needed by its regular limit.
All radii/thresholds in the compact enlarged support are selected before the
family is used. No separate positive-time metric inequality is passed in. -/
theorem c30rTod6_one_original_punctured_clock_window_over_the_physical_finite_end_cap_feeds_every_true_filling_root_and_its_signed_limit_without_a_second_metric_time_test
 (H:ClassificationInput (M:=M) (S:=S))(Qe:ActualNormalizedErnstPotentials H)
 (θ:C→OpenPartialHomeomorph C Ω)(X:C→E→M)(g:C→ℝ→Cov2)(O:C→Opens E)(near:C→Set C)
 (κ μ ν B:ℝ)(κpos:0<κ)(μpos:0<μ)(νpos:0<ν)(Bnon:0≤B)(source:∀i,near i⊆(θ i).source)
 (book:c30rTod6ThisActualCompactFiniteGravityEndHasOneUniformCentralSlopePrice H Qe θ X g O near κ μ ν B):
 ∃tmin m:ℝ,0<tmin ∧ 1≤m ∧ ∀p₀:C,∃i:C,p₀∈near i ∧ ∀Kcap:Set V,IsCompact Kcap→
 ∃S₀:Set V,IsCompact S₀ ∧ Kcap⊆S₀ ∧
 ∀(N:RestActualOriginalPhysicalEndReceipt H τ){Y:Type*}[TopologicalSpace Y]
  (e:OpenPartialHomeomorph (C30RBase H) (ℝ×Y))(k:OpenPartialHomeomorph Y Ω)(act:StationaryFlow Y)
  (raw:Opens E)(g₁:Cov2)(own:C30RTod6TruePositiveErnstAndVelocityRoom Qe (X i) g₁ raw)(σ lo:ℝ),
 let y:=(θ i) p₀
 c30rTod6TheOriginalPuncturedMaterialClockWorksOnEveryTruePositiveCompactSupport H N e k act (X i) raw μ ν κ σ lo y→
 ∃ε₀>0,∃Z:Opens E,∀ε∈Ioc (0:ℝ) ε₀,
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 let f:=fun z:E=>c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ z
 let G:=fun t:ℝ=>c30rTod6OriginalPhysicalPositiveZoom (X i) (c30rGlobalSharpTensor Qe t) μ ν κ ε y
 let q:=fun x:V×ℝ=>e.symm (-Real.log (ε*x.1 0),act.eval (-x.2) (k.symm (y+ε • (x.1 1,x.1 2))))
 MapsTo f Z (c30rTod6GenuineTwoOpenPositiveAxes raw) ∧
 (∀z∈Z,(N.product (σ*(actualAxisRepack z).1,q ((actualAxisRepack z).2,(actualAxisRepack z).1))).val=X i (f z)) ∧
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
    (N.product (u n (P n qr),qr)).val=X i (f (actualAxisRepack.symm (h n x,x)))) ∧
  (∀K:Set V,IsCompact K→K⊆Dpos→∀ᶠ n in atTop,K⊆F.uncut n) ∧
  (⋃j:ℕ,ball (a j).z (a j).R)=(Dpos:Set V) ∧ (∀j,(a j).H=B ∧ (a j).M=m) ∧
  ∀x∈Dpos,
  (∀ᶠ n in atTop,let z:=actualGraphTiltedRepackImmersion (h n) x;let pp:=actualGraphVerticalPhysicalSlope (h n)
   tmin/(x 0)^2≤graphActualClockSquare (G (s n)) (axisRead 0) z ∧
   -chartB (G (s n)) z (stationaryGraphNormalCoord (G (s n)) pp z) (graphActualTemporalObserver (G (s n)) (axisRead 0) z)≤m) ∧
  ∀v∈Icc δ 1,∀t:ℝ,|t|≤B→let z:=actualAxisRepack.symm (t,endUnitAxis 0)
    let Gc:=c30rTod6OriginalPhysicalPositiveZoom (X i) (c30rGlobalSharpTensor Qe v) μ ν κ (ε*x 0) (y+ε • (x 1,x 2))
    IsUnit (Gc z).det ∧ (Gc z).transpose=Gc z ∧
    (∃T:E≃L[ℝ]E,∀w w',chartB Gc z w w'=graphMinkowskiPair (T w) (T w')) ∧ Gc z 0 0≤ -tmin:=by
 classical
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 obtain ⟨tmin,m,tp,mp,all⟩:=c30rTod6_the_whole_enlarged_support_of_a_true_punctured_end_has_the_same_timelike_metric_clock_on_its_positive_part_as_the_measured_annulus_book_for_all_actual_late_fillings H Qe θ X g O near κ μ ν B Bnon source book
 refine ⟨tmin,m,tp,mp,?_⟩;intro p₀
 obtain ⟨i,pi,each⟩:=all p₀
 refine ⟨i,pi,?_⟩;intro Kcap kc
 obtain ⟨S₀,ε₁,cs,ksub,e1p,physical⟩:=each Kcap kc
 refine ⟨S₀,cs,ksub,?_⟩
 intro N Y _ e k act raw g₁ own σ lo y reader
 let S₄:Set E:=actualAxisRepack.symm '' ((Icc (-B) B)×ˢS₀)
 have cs₄:IsCompact S₄:=(isCompact_Icc.prod cs).image actualAxisRepack.symm.continuous
 obtain ⟨ε₂,e2p,Z,incZ,clock⟩:=reader S₄ cs₄
 refine ⟨min ε₁ ε₂,lt_min e1p e2p,Z,?_⟩;intro ε he f G q
 have he₁:ε∈Ioc (0:ℝ) ε₁:=⟨he.1,he.2.trans (min_le_left _ _)⟩
 have he₂:ε∈Ioc (0:ℝ) ε₂:=⟨he.1,he.2.trans (min_le_right _ _)⟩
 obtain ⟨negative,whole⟩:=physical ε he₁
 have maps:MapsTo f Z (c30rTod6GenuineTwoOpenPositiveAxes raw):=fun z hz=>(clock ε he₂ z hz).1
 have literal(z:E)(hz:z∈Z):(N.product (σ*(actualAxisRepack z).1,q ((actualAxisRepack z).2,(actualAxisRepack z).1))).val=X i (f z):=by
   exact (clock ε he₂ z hz).2.2.2
 have box(x:V)(hx:x∈S₀)(px:0<x 0)(t:ℝ)(ht:|t|≤B):actualAxisRepack.symm (t,x)∈Z:=by
   have zpos:0<axisRead 1 (actualAxisRepack.symm (t,x)):=by rw [(trueComponentsOfTheMaterialHeightOverTheNormalizedSpatialCapHQ t x).2.1];exact px
   exact incZ ⟨⟨(t,x),⟨abs_le.mp ht,hx⟩,rfl⟩,zpos⟩
 have short(x:V)(hx:x∈S₀)(px:0<x 0):ε*x 0<Real.exp (-lo) ∧ y+ε • (x 1,x 2)∈k.target:=by
   have zZ:=box x hx px 0 (by simpa only [abs_zero] using Bnon)
   have rc:=clock ε he₂ _ zZ
   obtain ⟨ct,c0,c1,c2⟩:=trueComponentsOfTheMaterialHeightOverTheNormalizedSpatialCapHQ 0 x
   simpa only [c30rTod5FiniteZoomMaterialRadius,c30rTod5FiniteZoomMaterialAngle,c0,c1,c2] using And.intro rc.2.1.2 rc.2.2.1
 have tube(x:V)(hx:x∈S₀)(px:0<x 0)(t:ℝ)(ht:|t|≤B):actualAxisRepack.symm (t,x)∈Z ∧ ∀w∈Icc (0:ℝ) 1,G w (actualAxisRepack.symm (t,x)) 0 0<0:=
   ⟨box x hx px t ht,fun w hw=>negative x hx px w hw t ht⟩
 refine ⟨maps,literal,box,?_⟩
 intro Dpos nd sub xpos T _ _ _ _ A D P δ s levels cuts sd dp cutLimit u smooth adm zero Lor U sameChart qPage roots
 have sf(n:ℕ):s n∈Icc (0:ℝ) 1:=⟨dp.trans (sd n).1,(sd n).2⟩
 let trueU:=c30rTod6GenuineTwoOpenPositiveAxes raw
 have base:=c30rTod6_the_normalized_undeformed_matrix_already_has_its_own_nonzero_density_for_every_true_positive_end_sample Qe (X i) g₁ raw own μ ν κ ε μpos νpos κpos he.1 y Z maps
 obtain ⟨v,rows,gs,vs,as_,bs,ps⟩:=own
 have phys(z:E)(hz:z∈Z):MDifferentiableAt STModel STModel (X i) (f z) ∧ (N.product (σ*(actualAxisRepack z).1,q ((actualAxisRepack z).2,(actualAxisRepack z).1))).val=X i (f z):=
   ⟨((rows _ (maps hz)).1.1.mdifferentiableAt (by simp)),literal z hz⟩
 obtain ⟨h,F,win,normal,root,covered⟩:=
   c30rTod6_the_actual_native_positive_exhaustion_has_one_open_canonical_Ernst_chamber_and_eventually_contains_each_true_compact_material_window_of_the_same_registered_maximal_solutions
      N Qe A D P s levels cuts sf cutLimit u smooth adm zero Lor e k act (X i) trueU g₁ v (Qe.a∘X i) (Qe.b∘X i) (Qe.ψ∘X i)
        (fun z hz=>(rows z hz).2.2.1) (fun z hz=>(rows z hz).2.2.2.1) (fun _ _=>⟨rfl,rfl,rfl⟩)
        gs (vs.mono (fun _ hx=>hx.1)) as_ bs ps (fun z hz=>(rows z hz).2.2.2.2)
      μ ν κ ε σ lo B he.1 y Z maps base phys sameChart qPage roots
 let F' : C30RTod6OriginalUncutPhysicalFillingGeometry G s h:=
   { F with
     uncut := fun n=>F.uncut n∩(U n:Set V)
     openUncut := fun n=>(F.openUncut n).inter (U n).isOpen
     event := fun n _ hq=>F.event n hq.1
     graphS := fun n=>(F.graphS n).mono inter_subset_left
     obsS := fun n=>(F.obsS n).mono inter_subset_left
     intrinsic := fun n x hq=>F.intrinsic n x hq.1 }
 have ds₀:(Dpos:Set V)⊆S₀:=sub.trans ksub
 have good(K:Set V)(sk:K⊆S₀)(pos:∀x∈K,0<x 0):
     ∀x∈K,0<ε*x 0 ∧ ε*x 0<Real.exp (-lo) ∧ y+ε • (x 1,x 2)∈k.target:=
     fun x hx=>⟨mul_pos he.1 (pos x hx),short x (sk hx) (pos x hx)⟩
 have both(K:Set V)(ck:IsCompact K)(sk:K⊆S₀)(pos:∀x∈K,0<x 0):∀ᶠ n in atTop,K⊆F'.uncut n:=by
   have old:=c30rTod6EveryCompactActualNativeHeightDomainAppearsAtOneCommonCutHB k y ε lo cuts cutLimit K ck (good _ sk pos)
   have actual:=covered K ck (good _ sk pos)
      (fun x hx t ht=>(tube x (sk hx) (pos x hx) t ht).1)
      (fun x hx t ht=>(tube x (sk hx) (pos x hx) t ht).2)
   filter_upwards [old,actual] with n h₁ h₂
   exact fun x hx=>⟨h₂ hx,h₁ hx⟩

 have every(K:Set V)(ck:IsCompact K)(sk:K⊆S₀)(ps:∀q∈K,0<q 0):
    ∀ᶠ n in atTop,K⊆F'.uncut n ∧ ∀q∈K,|h n q|≤B:=
   (both K ck sk ps).mono (fun n inside=>⟨inside,fun q hq=>(root n q (inside hq).2).1⟩)
 obtain ⟨⟨a,ac,ah⟩,paid⟩:=whole Dpos nd sub xpos δ s h F' dp sd every (fun v hv x hx t ht=>win ⟨⟨dp.trans hv.1,hv.2⟩,(tube x (ds₀ hx) (xpos _ hx) t ht).1⟩)
 refine ⟨h,F',a,root,?_,(fun K ck kd=>both K ck (kd.trans ds₀) (fun x hx=>xpos x (kd hx))),ac,ah,paid⟩
 intro n x hx xu
 have rt:=root n x xu
 change (N.product (u n (P n (q (x,h n x))),q (x,h n x))).val=X i (f (actualAxisRepack.symm (h n x,x)))
 rw [←(rt.2 (h n x)).mpr rfl]
 have inZ:actualAxisRepack.symm (h n x,x)∈Z:=(tube x (ds₀ hx) (xpos x hx) (h n x) rt.1).1
 simpa only [ContinuousLinearEquiv.apply_symm_apply] using literal _ inZ

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_one_original_punctured_clock_window_over_the_physical_finite_end_cap_feeds_every_true_filling_root_and_its_signed_limit_without_a_second_metric_time_test
