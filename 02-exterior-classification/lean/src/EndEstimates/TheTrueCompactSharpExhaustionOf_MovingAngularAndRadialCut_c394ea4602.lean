import C30RTod6TheActualNativePositiveEndExhaustionHasOneOpenPhysicalLorentzParameterRoomAndEventuallyContainsEveryTrueOriginalCompactAngularAndRadialWindowOfItsSameSolutions
import C30RTod6TheNativeRecedingPhysicalRootsOnEveryStrictlyPositiveCompactProduceAllTrueAnnularDerivativesWithOneScaleAcrossTheEntireOriginalCapEvenAtTheMissingRim
import C30RTod6TheUncutRecedingOriginalPositiveEndFamilyItselfSelectsASingleSmoothPhysicalLimitOnEveryPuncturedWindowUsingOneScaleAndAllMovingJets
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

private theorem c30rTod6EveryCompactActualNativeHeightDomainAppearsAtOneCommonCut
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

private theorem c30rTod6TheActualMovingCoordinateLimitReadsTheOriginalUnderlyingSpacetimeEvents
 {Y:Type*}[TopologicalSpace Y](F:E→Y)(O:Opens E)(cont:ContinuousOn F O)
 (D:Set V)(h:ℕ→V→ℝ)(w:V→ℝ)(ev:ℕ→V→Y)(B:ℝ)(U:ℕ→Set V)
 (live:∀n,∀x∈D,x∈U n→|h n x|≤B ∧ ev n x=F (actualAxisRepack.symm (h n x,x)))
 (tube:∀x∈D,∀t:ℝ,|t|≤B→actualAxisRepack.symm (t,x)∈O)
 (K:Set V)(kc:IsCompact K)(kd:K⊆D)(inside:∀ᶠ n in atTop,K⊆U n)
 (s:ℕ→ℕ)(ss:StrictMono s)(x:ℕ→V)(fixed:∀n,x n∈K)(p:V)(pin:p∈K)
 (conv:Tendsto (fun n=>actualAxisRepack.symm (h (s n) (x n),x n)) atTop (𝓝 (actualAxisRepack.symm (w p,p)))):
 Tendsto (fun n=>ev (s n) (x n)) atTop (𝓝 (F (actualAxisRepack.symm (w p,p)))):=by
 have c:Continuous (fun v:E=>(actualAxisRepack v).1):=continuous_fst.comp actualAxisRepack.continuous
 have time:Tendsto (fun n=>h (s n) (x n)) atTop (𝓝 (w p)):=by
   have u:=(c.tendsto _).comp conv
   change Tendsto (fun n=>(actualAxisRepack (actualAxisRepack.symm (h (s n) (x n),x n))).1) atTop (𝓝 ((actualAxisRepack (actualAxisRepack.symm (w p,p))).1)) at u
   simpa only [ContinuousLinearEquiv.apply_symm_apply] using u
 have yes:=ss.tendsto_atTop.eventually inside
 have obs:∀ᶠ n in atTop,|h (s n) (x n)|≤B ∧ ev (s n) (x n)=F (actualAxisRepack.symm (h (s n) (x n),x n)):=
   yes.mono (fun n hn=>live (s n) (x n) (kd (fixed _)) (hn (fixed _)))
 have bound:|w p|≤B:=le_of_tendsto time.abs (obs.mono (fun n h=>h.1))
 have room:=tube p (kd pin) (w p) bound
 exact (((cont.continuousAt (O.isOpen.mem_nhds room)).tendsto).comp conv).congr' (obs.mono (fun _ h=>h.2.symm))

/-- On the true positive half of one genuine finite end and its actual late compact ADM zeros, take one subsequence for all radii in the open punctured room, even when its closure meets the missing face. The moving cuts converge not just as abstract Euclidean jets but at the genuine events of N.product on the original spacetime. -/
theorem c30rTod6_one_sequence_of_actual_original_compact_ADM_zeros_at_a_positive_end_converges_to_its_smooth_punctured_maximal_section_in_the_true_physical_writer_and_also_at_the_original_spacetime_events_of_all_moving_cut_points
 (H:ClassificationInput (M:=M) (S:=S))(Qe:ActualNormalizedErnstPotentials H)
 (θ:C→OpenPartialHomeomorph C Ω)(X:C→E→M)(g:C→ℝ→Cov2)(O:C→Opens E)(near:C→Set C)
 (κ μ ν B:ℝ)(Bnon:0≤B)(source:∀i,near i⊆(θ i).source)
 (book:c30rTod6ThisActualCompactFiniteGravityEndHasOneUniformCentralSlopePrice H Qe θ X g O near κ μ ν B):
 ∀p₀:C,∃i:C,p₀∈near i ∧ ∀Kcap:Set V,IsCompact Kcap→∃S₀:Set V,IsCompact S₀ ∧ Kcap⊆S₀ ∧
 (∃R A:ℝ,0<R ∧ 0<A ∧ S₀=Kcap∪((fun q:V×V=>c30rTod6TrueRindlerSpatialRecenter (q.1 0) (q.1 1,q.1 2) q.2) ''
 (Kcap ×ˢ {y:V| |c30rTod5FiniteComparisonLog R y|≤R ∧ |y 1|≤A ∧ |y 2|≤A}))) ∧
 ∃ε₀>0,∀ε∈Ioc (0:ℝ) ε₀,
 ∀Dpos:Opens V,(Dpos:Set V).Nonempty→(Dpos:Set V)⊆Kcap→(∀x∈Dpos,0<x 0)→
 ∀(N:RestActualOriginalPhysicalEndReceipt H τ){T:ℕ→Type uT}[∀n,TopologicalSpace (T n)][∀n,T2Space (T n)][∀n,ChartedSpace V (T n)][∀n,IsManifold CutModel ∞ (T n)]
 (A:∀n,ActualSpatialMetricAtlas (T n))(D:∀n,ActualFillingNativeADMAtlas (A n))(P:∀n,OpenPartialHomeomorph (C30RBase H) (T n))
 (δ:ℝ)(s levels cuts:ℕ→ℝ),(∀n,s n∈Icc δ 1)→0≤δ→Tendsto cuts atTop atTop→
 ∀u:∀n,T n→ᵇℝ,(∀n p,ContDiffOn ℝ ∞ (u n∘((A n).chart p).symm) ((A n).chart p).target)→
 (∀n,(D n).pressureAdmissible (levels n) (u n))→(∀n,actualFillingCompactADMPhysicalResidual (A n) (D n) (levels n) (u n)=0)→
 (∀n p x,x∈((A n).chart p).target→∃L:E≃L[ℝ]E,∀v w,chartB ((D n).metricAt (levels n) p) (actualAxisRepack.symm (0,x)) v w=graphMinkowskiPair (L v) (L w))→
 ∀{Y:Type*}[TopologicalSpace Y](e:OpenPartialHomeomorph (C30RBase H) (ℝ×Y))(k:OpenPartialHomeomorph Y Ω)(act:StationaryFlow Y)
 (raw:Opens E)(g₁:Cov2)(v:E→E)(a b ψ:E→ℝ),
 (∀z∈raw,g₁ z=restMassActualNativeSpacetimeTensorPull (X i) H.g z)→(∀z∈raw,mfderiv STModel STModel (X i) z (v z)=H.T (X i z))→
 (∀z∈raw,a z=Qe.a (X i z) ∧ b z=Qe.b (X i z) ∧ ψ z=Qe.ψ (X i z))→(∀j m:Ix4,ContDiffOn ℝ ∞ (fun z=>g₁ z j m) raw)→
 ContDiffOn ℝ ∞ v raw→ContDiffOn ℝ ∞ a raw→ContDiffOn ℝ ∞ b raw→ContDiffOn ℝ ∞ ψ raw→(∀z∈raw,c30rOriginalF H (X i z)<1)→
 ∀(σ lo:ℝ)(Z:Opens E),
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 let y:=(θ i) p₀
 let f:=fun z:E=>c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ z
 let G:=fun t:ℝ=>c30rTod6OriginalPhysicalPositiveZoom (X i) (c30rGlobalSharpTensor Qe t) μ ν κ ε y
 let U:=fun n:ℕ=>c30rTod6EntireOriginalMovingAnnulus k y ε (cuts n) lo
 let q:=fun x:V×ℝ=>e.symm (-Real.log (ε*x.1 0),act.eval (-x.2) (k.symm (y+ε • (x.1 1,x.1 2))))
 MapsTo f Z raw→(∀z∈Z,IsUnit (G 1 z).det)→
 (∀z∈Z,MDifferentiableAt STModel STModel (X i) (f z) ∧ (N.product (σ*(actualAxisRepack z).1,q ((actualAxisRepack z).2,(actualAxisRepack z).1))).val=X i (f z))→
 (∀n p x,p∈(P n).source→x∈(P n).source→x∈(extChartAt CutModel p).source→let j:=extChartAt CutModel p
  P n x∈((A n).chart (P n p)).source ∧ (A n).chart (P n p) (P n x)=j x ∧ ∀t:ℝ,(D n).metricAt (levels n) (P n p) (actualAxisRepack.symm (t,j x))=c30rGSharpFromOriginal N Qe p (s n) (actualAxisRepack.symm (t,j x)))→
 (∀n,∀x∈U n,∀t:ℝ,q (x,t)∈(P n).source ∧ ContMDiffAt 𝓘(ℝ,V×ℝ) CutModel ∞ q (x,t))→
 (∀n,∃h:V→ℝ,ContDiffOn ℝ ∞ h (U n) ∧ ∀x∈U n,|h x|≤B ∧ (∀t:ℝ,σ*t=u n (P n (q (x,t))) ↔ t=h x))→
 (∀x∈S₀,0<x 0→ε*x 0<Real.exp (-lo) ∧ y+ε • (x 1,x 2)∈k.target)→
 (∀x∈S₀,0<x 0→∀t:ℝ,|t|≤B→actualAxisRepack.symm (t,x)∈Z ∧ ∀w∈Icc (0:ℝ) 1,G w (actualAxisRepack.symm (t,x)) 0 0<0)→
 ∃(h:ℕ→V→ℝ)(d:ℕ→ℕ)(s₀:ℝ)(w:V→ℝ),
 (∀n,∀x∈U n,|h n x|≤B ∧ (∀t:ℝ,σ*t=u n (P n (q (x,t))) ↔ t=h n x)) ∧
 StrictMono d ∧ s₀∈Icc δ 1 ∧ Tendsto (fun n=>s (d n)) atTop (𝓝 s₀) ∧
 ContDiffOn ℝ ∞ w Dpos ∧ (∀x∈Dpos,Tendsto (fun n=>actualGraphFullJetDisplay (h (d n)) x) atTop (𝓝 (actualGraphFullJetDisplay w x))) ∧
 (∀x∈Dpos,c30rTod6SameFinitePhysicalMaximalEquation G s₀ w x) ∧
 ∀K:Set V,IsCompact K→K⊆Dpos→∀xn:ℕ→V,(∀n,xn n∈K)→
  ∃(b₁:ℕ→ℕ)(p:V),StrictMono b₁ ∧ p∈K ∧ Tendsto (fun n=>xn (b₁ n)) atTop (𝓝 p) ∧
  Tendsto (fun n=>actualAxisRepack.symm (h (d (b₁ n)) (xn (b₁ n)),xn (b₁ n))) atTop (𝓝 (actualAxisRepack.symm (w p,p))) ∧
  (∀j:Ix3,Tendsto (fun n=>actualGraphVerticalPhysicalSlope (h (d (b₁ n))) (actualAxisRepack.symm (h (d (b₁ n)) (xn (b₁ n)),xn (b₁ n))) j) atTop (𝓝 (actualGraphVerticalPhysicalSlope w (actualAxisRepack.symm (w p,p)) j))) ∧
  Tendsto (fun n=>let l:=d (b₁ n);let x:=xn (b₁ n);let qr:=q (x,h l x)
             (N.product (u l (P l qr),qr)).val) atTop (𝓝 (X i (f (actualAxisRepack.symm (w p,p))))) :=by
 classical
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 intro p₀
 obtain ⟨i,foot,whole⟩:=
    c30rTod6_a_single_actual_receding_family_in_the_genuine_positive_collar_selects_one_smooth_maximal_limit_in_its_original_physical_metric_on_the_entire_open_punctured_window_and_all_moving_points_with_one_subsequence
      H Qe θ X g O near κ μ ν B Bnon source book p₀
 refine ⟨i,foot,?_⟩
 intro Kcap kc
 obtain ⟨S₁,scap,shape,ε₀,ep,get⟩:=whole Kcap kc
 let S₀:=Kcap∪S₁
 refine ⟨S₀,kc.union scap,subset_union_left,?_,ε₀,ep,?_⟩
 · obtain ⟨r,a,rp,ap,h⟩:=shape
   exact ⟨r,a,rp,ap,congrArg (fun s:Set V=>Kcap∪s) h⟩
 intro ε he Dpos nd sub xpos N T _ _ _ _ A D P δ s levels cuts sd dp cutLimit u smooth adm zero Lor Y _ e k act raw g₁ v a b ψ rg push pot gs vS aS bS ψS gap σ lo Z y f G U q maps base physical sameChart qPage roots short tube
 have sf(n:ℕ):s n∈Icc (0:ℝ) 1:=⟨dp.trans (sd n).1,(sd n).2⟩
 obtain ⟨h,F,win,normal,root,covered⟩:=
   c30rTod6_the_actual_native_positive_exhaustion_has_one_open_canonical_Ernst_chamber_and_eventually_contains_each_true_compact_material_window_of_the_same_registered_maximal_solutions
      N Qe A D P s levels cuts sf cutLimit u smooth adm zero Lor e k act (X i) raw g₁ v a b ψ rg push pot gs vS aS bS ψS gap
      μ ν κ ε σ lo B he.1 y Z maps base physical sameChart qPage roots
 let F' : C30RTod6OriginalUncutPhysicalFillingGeometry G s h:=
   { F with
     uncut := fun n=>F.uncut n∩(U n:Set V)
     openUncut := fun n=>(F.openUncut n).inter (U n).isOpen
     event := fun n _ hq=>F.event n hq.1
     graphS := fun n=>(F.graphS n).mono inter_subset_left
     obsS := fun n=>(F.obsS n).mono inter_subset_left
     intrinsic := fun n x hq=>F.intrinsic n x hq.1 }
 have ss₀:S₁⊆S₀:=subset_union_right
 have ds₀:(Dpos:Set V)⊆S₀:=sub.trans subset_union_left
 have good(K:Set V)(sk:K⊆S₀)(pos:∀x∈K,0<x 0):
     ∀x∈K,0<ε*x 0 ∧ ε*x 0<Real.exp (-lo) ∧ y+ε • (x 1,x 2)∈k.target:=
     fun x hx=>⟨mul_pos he.1 (pos x hx),short x (sk hx) (pos x hx)⟩
 have both(K:Set V)(ck:IsCompact K)(sk:K⊆S₀)(pos:∀x∈K,0<x 0):∀ᶠ n in atTop,K⊆F'.uncut n:=by
   have old:=c30rTod6EveryCompactActualNativeHeightDomainAppearsAtOneCommonCut k y ε lo cuts cutLimit K ck (good _ sk pos)
   have actual:=covered K ck (good _ sk pos)
      (fun x hx t ht=>(tube x (sk hx) (pos x hx) t ht).1)
      (fun x hx t ht=>(tube x (sk hx) (pos x hx) t ht).2)
   filter_upwards [old,actual] with n h₁ h₂
   exact fun x hx=>⟨h₂ hx,h₁ hx⟩
 let ρ:V→ℝ:=fun x=>ε*x 0
 have rc:Continuous ρ:=continuous_const.mul ((EuclideanSpace.proj 0:V→L[ℝ]ℝ).continuous)
 obtain ⟨wall,wt,_,openAt⟩:=c30rTod6_the_largest_missing_positive_radius_of_the_actual_filling_on_a_compact_cap_vanishes_if_every_strictly_positive_compact_is_eventually_present S₁ scap ρ rc F'.uncut
    (fun K ck sk pos=>both K ck (sk.trans ss₀) (fun x hx=>(mul_pos_iff_of_pos_left he.1).mp (pos x hx)))
 obtain ⟨d,s₀,w,dd,sb,sc,sw,jets,law,moving⟩:=
   get ε he Dpos nd sub xpos δ s h F' sd dp
     (fun v hv x hx t ht=>win ⟨⟨dp.trans hv.1,hv.2⟩,(tube x (ds₀ hx) (xpos x hx) t ht).1⟩)
     wall wt (fun n x hx _ hi=>openAt n x hx hi) (fun n x _ _ hx=>(root n x hx.2).1)
 refine ⟨h,d,s₀,w,root,dd,sb,sc,sw,jets,law,?_⟩
 intro K ck kd xn fix
 obtain ⟨b₁,p,bs,pin,clim,evlim,slim⟩:=moving K ck kd xn fix
 refine ⟨b₁,p,bs,pin,clim,evlim,slim,?_⟩
 let ev:=fun (n:ℕ)(x:V)=>let qr:=q (x,h n x);(N.product (u n (P n qr),qr)).val
 let transport:=fun z:E=>X i (f z)
 have fs:ContDiff ℝ ∞ f:=(contDiff_const (c:=c30rTod5LiftArmScreen y)).add ((contDiff_const (c:=ε)).smul (both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room μ ν κ).1)
 have cf:Continuous f:=fs.continuous
 have tc:ContinuousOn transport Z:=fun z hz=>((physical z hz).1.continuousAt.comp cf.continuousAt).continuousWithinAt
 have eReal(n:ℕ)(x:V)(xd:x∈Dpos)(xu:x∈U n):
     |h n x|≤B ∧ ev n x=transport (actualAxisRepack.symm (h n x,x)):=by
   have rd:=root n x xu
   refine ⟨rd.1,?_⟩
   change (N.product (u n (P n (q (x,h n x))),q (x,h n x))).val=X i (f (actualAxisRepack.symm (h n x,x)))
   rw [←(rd.2 (h n x)).mpr rfl]
   have z0:actualAxisRepack.symm (h n x,x)∈Z:=(tube x (ds₀ xd) (xpos x xd) (h n x) rd.1).1
   simpa only [ContinuousLinearEquiv.apply_symm_apply] using (physical _ z0).2
 have ki:∀ᶠ n in atTop,K⊆(U n:Set V):=
    c30rTod6EveryCompactActualNativeHeightDomainAppearsAtOneCommonCut k y ε lo cuts cutLimit K ck (good _ (kd.trans ds₀) (fun x hx=>xpos x (kd hx)))
 exact c30rTod6TheActualMovingCoordinateLimitReadsTheOriginalUnderlyingSpacetimeEvents transport Z tc Dpos h w ev B (fun n=>(U n:Set V)) eReal
      (fun x xd t ht=>(tube x (ds₀ xd) (xpos x xd) t ht).1) K ck kd ki (d∘b₁) (dd.comp bs) (xn∘b₁) (fun n=>fix _) p pin evlim
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_one_sequence_of_actual_original_compact_ADM_zeros_at_a_positive_end_converges_to_its_smooth_punctured_maximal_section_in_the_true_physical_writer_and_also_at_the_original_spacetime_events_of_all_moving_cut_points
