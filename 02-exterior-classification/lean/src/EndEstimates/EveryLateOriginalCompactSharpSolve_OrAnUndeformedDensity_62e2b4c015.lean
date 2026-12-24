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

private theorem tod6AnActualPositiveOpenRoomHasAnInternalAnnulusCover
 (D:Opens V)(nd:(D:Set V).Nonempty):
 ∃(z:ℕ→V)(r:ℕ→ℝ),(∀j,0<r j ∧ closedBall (z j) (2*r j) ⊆ (D:Set V)) ∧ (⋃j,ball (z j) (r j))=(D:Set V):=by
 classical
 letI:Nonempty ↥D:=by obtain ⟨x,hx⟩:=nd;exact ⟨⟨x,hx⟩⟩
 have loc(y:↥D):∃r:ℝ,0<r ∧ closedBall y.val (2*r)⊆(D:Set V):=by
   obtain ⟨a,ap,small⟩:=Metric.mem_nhds_iff.mp (D.isOpen.mem_nhds y.property)
   refine ⟨a/3,by linarith only [ap],?_⟩
   intro x hx
   apply small
   exact (Metric.mem_closedBall.mp hx).trans_lt (by linarith only [ap])
 choose r hr small using loc
 let U:↥D→Set V:=fun y=>ball y.val (r y)
 have tot:(D:Set V)⊆⋃y,U y:=fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr ⟨x,hx⟩)⟩
 obtain ⟨ι,cover⟩:=(HereditarilyLindelofSpace.isLindelof (D:Set V)).indexed_countable_subcover U (fun _=>isOpen_ball) tot
 refine ⟨fun j=>(ι j).val,fun j=>r (ι j),fun j=>⟨hr _,small _⟩,Subset.antisymm ?_ cover⟩
 intro x hx
 obtain ⟨j,hx⟩:=mem_iUnion.mp hx
 apply small (ι j)
 exact (Metric.mem_ball.mp hx).le.trans (by linarith only [hr (ι j)])

/-- One actual uncut compact ADM solution on a positive finite end supplies both its genuine graph events and the entire annulus book used by the fixed-sphere physical observer argument. The parameter, the selected original root, and its angle sheets are preserved. -/
theorem c30rTod6_the_genuine_late_compact_ADM_solutions_on_the_actual_positive_end_produce_the_same_original_physical_roofs_and_all_measured_annuli_required_for_the_fixed_rim_lapse
 (H:ClassificationInput (M:=M) (S:=S))(Qe:ActualNormalizedErnstPotentials H)
 (θ:C→OpenPartialHomeomorph C Ω)(X:C→E→M)(g:C→ℝ→Cov2)(O:C→Opens E)(near:C→Set C)
 (κ μ ν B:ℝ)(κpos:0<κ)(μpos:0<μ)(νpos:0<ν)(Bnon:0≤B)(source:∀i,near i⊆(θ i).source)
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
 (raw:Opens E)(g₁:Cov2)(own:C30RTod6TruePositiveErnstAndVelocityRoom Qe (X i) g₁ raw),
 ∀(σ lo:ℝ)(Z:Opens E),
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 let y:=(θ i) p₀
 let f:=fun z:E=>c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ z
 let G:=fun t:ℝ=>c30rTod6OriginalPhysicalPositiveZoom (X i) (c30rGlobalSharpTensor Qe t) μ ν κ ε y
 let U:=fun n:ℕ=>c30rTod6EntireOriginalMovingAnnulus k y ε (cuts n) lo
 let q:=fun x:V×ℝ=>e.symm (-Real.log (ε*x.1 0),act.eval (-x.2) (k.symm (y+ε • (x.1 1,x.1 2))))
 MapsTo f Z (c30rTod6GenuineTwoOpenPositiveAxes raw)→
 (∀z∈Z,(N.product (σ*(actualAxisRepack z).1,q ((actualAxisRepack z).2,(actualAxisRepack z).1))).val=X i (f z))→
 (∀n p x,p∈(P n).source→x∈(P n).source→x∈(extChartAt CutModel p).source→let j:=extChartAt CutModel p
  P n x∈((A n).chart (P n p)).source ∧ (A n).chart (P n p) (P n x)=j x ∧ ∀t:ℝ,(D n).metricAt (levels n) (P n p) (actualAxisRepack.symm (t,j x))=c30rGSharpFromOriginal N Qe p (s n) (actualAxisRepack.symm (t,j x)))→
 (∀n,∀x∈U n,∀t:ℝ,q (x,t)∈(P n).source ∧ ContMDiffAt 𝓘(ℝ,V×ℝ) CutModel ∞ q (x,t))→
 (∀n,∃h:V→ℝ,ContDiffOn ℝ ∞ h (U n) ∧ ∀x∈U n,|h x|≤B ∧ (∀t:ℝ,σ*t=u n (P n (q (x,t))) ↔ t=h x))→
 (∀x∈S₀,0<x 0→ε*x 0<Real.exp (-lo) ∧ y+ε • (x 1,x 2)∈k.target)→
 (∀x∈S₀,0<x 0→∀t:ℝ,|t|≤B→actualAxisRepack.symm (t,x)∈Z ∧ ∀w∈Icc (0:ℝ) 1,G w (actualAxisRepack.symm (t,x)) 0 0<0)→

 ∃(h:ℕ→V→ℝ)(F:C30RTod6OriginalUncutPhysicalFillingGeometry G s h)
   (a:ℕ→C30RTod6ActualGeometricMeasurementsOnOneOriginalFiniteComparisonAnnulus G δ s h),
  (∀n,∀x∈U n,|h n x|≤B ∧ ∀t:ℝ,σ*t=u n (P n (q (x,t))) ↔ t=h n x) ∧
  (∀n,∀x∈Dpos,x∈U n→let qr:=q (x,h n x);
    (N.product (u n (P n qr),qr)).val=X i (f (actualAxisRepack.symm (h n x,x)))) ∧
  (∀K:Set V,IsCompact K→K⊆Dpos→∀ᶠ n in atTop,K⊆F.uncut n) ∧
  (⋃j:ℕ,ball (a j).z (a j).R)=(Dpos:Set V) ∧ (∀j,(a j).H=B):=by
 classical
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 intro p₀
 obtain ⟨i,foot,whole⟩:=
   c30rTod6_the_actual_original_finite_end_atlas_and_just_the_one_receding_family_of_geometric_maximal_fillings_produce_their_measured_full_annulus_including_its_clock_floor_and_all_buffered_normal_angles H Qe θ X g O near κ μ ν B Bnon source book p₀
 refine ⟨i,foot,?_⟩
 intro Kcap kc
 obtain ⟨S₁,scap,shape,ε₀,ep,get⟩:=whole Kcap kc
 let S₀:=Kcap∪S₁
 refine ⟨S₀,kc.union scap,subset_union_left,?_,ε₀,ep,?_⟩
 · obtain ⟨r,a,rp,ap,h⟩:=shape
   exact ⟨r,a,rp,ap,congrArg (fun v:Set V=>Kcap∪v) h⟩
 intro ε he Dpos nd sub xpos N T _ _ _ _ A D P δ s levels cuts sd dp cutLimit u smooth adm zero Lor Y _ e k act raw g₁ own σ lo Z y f G U q maps literal sameChart qPage roots short tube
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
 have ss₀:S₁⊆S₀:=subset_union_right
 have ds₀:(Dpos:Set V)⊆S₀:=sub.trans subset_union_left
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
 let ρ:V→ℝ:=fun x=>ε*x 0
 have rc:Continuous ρ:=continuous_const.mul ((EuclideanSpace.proj 0:V→L[ℝ]ℝ).continuous)
 obtain ⟨wall,wt,_,openAt⟩:=c30rTod6_the_largest_missing_positive_radius_of_the_actual_filling_on_a_compact_cap_vanishes_if_every_strictly_positive_compact_is_eventually_present S₁ scap ρ rc F'.uncut
    (fun K ck sk pos=>both K ck (sk.trans ss₀) (fun x hx=>(mul_pos_iff_of_pos_left he.1).mp (pos x hx)))

 obtain ⟨z,r,buffer,cover⟩:=tod6AnActualPositiveOpenRoomHasAnInternalAnnulusCover Dpos nd
 have one(j:ℕ):∃a:C30RTod6ActualGeometricMeasurementsOnOneOriginalFiniteComparisonAnnulus G δ s h,
    a.z=z j ∧ a.R=r j ∧ a.H=B:=
   get ε he (z j) (r j) (buffer j).1 ((buffer j).2.trans sub) (fun x hx=>xpos x ((buffer j).2 hx))
     δ s h F' sd dp (fun v hv x hx t ht=>win ⟨⟨dp.trans hv.1,hv.2⟩,(tube x (ds₀ ((buffer j).2 hx)) (xpos x ((buffer j).2 hx)) t ht).1⟩)
     wall wt (fun n x hx _ hi=>openAt n x hx hi) (fun n x _ _ hx=>(root n x hx.2).1)
 choose a az ar ah using one
 refine ⟨h,F',a,root,?_,(fun K ck kd=>both K ck (kd.trans ds₀) (fun x hx=>xpos x (kd hx))),?_,ah⟩
 · intro n x hx xu
   have rt:=root n x xu
   change (N.product (u n (P n (q (x,h n x))),q (x,h n x))).val=X i (f (actualAxisRepack.symm (h n x,x)))
   rw [←(rt.2 (h n x)).mpr rfl]
   have inZ:actualAxisRepack.symm (h n x,x)∈Z:=(tube x (ds₀ hx) (xpos x hx) (h n x) rt.1).1
   simpa only [ContinuousLinearEquiv.apply_symm_apply] using literal _ inZ
 · simpa only [az,ar] using cover

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_genuine_late_compact_ADM_solutions_on_the_actual_positive_end_produce_the_same_original_physical_roofs_and_all_measured_annuli_required_for_the_fixed_rim_lapse
