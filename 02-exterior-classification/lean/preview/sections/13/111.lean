import C30RTod6OneActualVanishingParameterSequencePaysItsUncutFinalOriginalSectionAllItsFirstJetsAndItsPhysicalHorizontalLapseOnEveryMarkedEndWithoutChangingTheSubsequence
import C30RTod6TheOriginalMarkedSpheresOfTheActualComparisonCutControlTheWholeRemainingBoundaryAngleOfLatePhysicalFillsAgainstOneUnchangedReference
import C30RTod6TheActualOuterFrontierOfTheSameOriginalCompactIsItsWholeTimelikeHarmonicSphereAndOnlyTheTrueInnerMarkedCutsRemain
import C30RTod5TheSameCofinalComparisonCutMeetsAllTrueOuterAndInnerPhysicalRadiusPricesAndKeepsItsWholeMarkedSphereR2
namespace EMClassification.Tod4
open Set Filter Function Matrix Topology
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic Tod3.SpinClifford Tod3.SwitchedFlux Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
variable {M S : Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local instance c30rOriginalFinalChosenRingChart : ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
local instance c30rOriginalFinalChosenRingManifold : IsManifold CutModel ∞ (C30RBase H):=H.actualOrbitIsManifold
local notation "Q₀" => C30RBase H

/-- The comparison cuts are genuinely constructed on the original orbit space before using the solutions. Each cut has an open neighbourhood retained by the very same family and one two-event height price, independently of the decreasing parameter bands. The outer sphere is the physical harmonic one; its Killing angle comes from contact. On the remaining boundary the two-clock angle is derived from the measured native clock on the finitely many physical spheres. The same diagonal furnishes the section, its normal and the lapse at every inner end. -/
theorem c30rTod6_the_real_moving_roots_on_their_actual_retained_pages_have_one_uncut_positive_zero_section_and_all_its_physical_inner_traces_from_their_own_measured_marked_spheres
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (T:M→ℝ)(smooth:ContMDiffOn STModel RModel ∞ T H.outside)
    (readT:∀q:H.actualOutsideOpen,N.product.symm q=(T q.val,H.actualOrbitProjection q))
    (future:∀q∈H.outside,∀v:TVec q,FutureCausal H.g H.timeDirection q v→
      0<actualStationaryRealTangent (mfderiv STModel RModel T q v))
    (raw:∀x∈H.outside,c30rOriginalF H x<1)
    (B:ℕ→Type*)[∀n,TopologicalSpace (B n)][∀n,T2Space (B n)][∀n,CompactSpace (B n)]
    [∀n,PreconnectedSpace (B n)][∀n,Nonempty (B n)]
    [∀n,ChartedSpace SpaceModel (B n)][∀n,IsManifold CutModel ∞ (B n)]
    (A:∀n,ActualSpatialMetricAtlas (B n))(F:∀n,C30RTod5ActualSameFillingSharpFamily (A n))
    (d s:ℕ→ℝ)(dp:∀n,0≤d n)(sp:∀n,s n∈Icc (d n) 1)(lim:Tendsto s atTop (𝓝 0))
    (C:∀(n:ℕ)(r:ℝ),r∈Icc (d n) 1→C30RTod5PhysicalFutureAffineColumn (A n) (F n) r)
    (flow:∀n (k:B n)(y:SpaceModel),y∈((A n).chart k).target→∃W:ℝ→SpaceModel,
      ContinuousOn W (Icc (d n) 1) ∧ (∀r (R:r∈Icc (d n) 1),(C n r R).v k y=W r) ∧
      W 1=c30rTod5ActualUnitTimeSpatialColumn ((F n).G 1 k y) ∧
      ∀i j,ContinuousOn (fun r=>(F n).G r k y i j) (Icc (d n) 1))
    (lor:∀(n:ℕ)(r:ℝ),r∈Icc (d n) 1→∀p y,y∈((A n).chart p).target→∃J:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀a b,actualFillingPair4 ((F n).G r p y) a b=graphMinkowskiPair (J a) (J b))
    (initial:∀n,∃p:B n,let y:=(A n).chart p p;let G:=((F n).nativeSharp (s n)).metricAt 0 p
      let z:=actualFillingNativeADMRead p y;let W:=actualAxisRepack.symm ((1:ℝ),(C n (s n) (sp n)).v p y)
      chartB G z (eAxis 0) (eAxis 0)<0 ∧ chartB G z W (eAxis 0)<0)
    (P:∀n,OpenPartialHomeomorph (C30RBase H) (B n))(q₀:C30RBase H)
    (u:∀n,B n→ᵇℝ)(sol:∀n,C30RTod5ActualNormalizedSharpZero (F n) (P n q₀) (s n) (u n))
    (Psm:∀n,ContMDiffOn CutModel CutModel ∞ (P n) (P n).source)
    (Pi:∀n,ContMDiffOn CutModel CutModel ∞ (P n).symm (P n).target)
    (ac:∀n p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ ((A n).chart p).symm ((A n).chart p).target)
    (reg:∀n p q,p∈(P n).source→q∈(P n).source→q∈(extChartAt CutModel p).source→
       P n q∈((A n).chart (P n p)).source ∧ (A n).chart (P n p) (P n q)=(extChartAt CutModel p) q ∧
       ∀r∈Icc (d n) 1,∀t:ℝ,((F n).nativeSharp r).metricAt 0 (P n p) (actualAxisRepack.symm (t,(extChartAt CutModel p) q))=
           c30rGSharpFromOriginal N Q p r (actualAxisRepack.symm (t,(extChartAt CutModel p) q)))
    (kept:∀E:Set Q₀,IsCompact E→∃O:Set Q₀,IsOpen O ∧ E⊆O ∧
       ∀ᶠn in atTop,O⊆(P n).source ∧ ∀p∈O,0<c30rTod5NativeSharpContactGap (F n)
          (fun r x=>c30rTod2OriginalStationaryComparisonL N Q r ((P n).symm x)) (s n) (u n) (P n p))
    (height:∀E:Set Q₀,IsCompact E→∃a:ℝ,∀ᶠn in atTop,∀p∈E,|u n (P n p)|≤a)
    {I:Type*}[Fintype I]{Y:I→Type*}[∀i,TopologicalSpace (Y i)][∀i,CompactSpace (Y i)]
    (C₀:ActualGraphNativeLogClockCollars Q₀ (Option I))(book:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q₀) Y)
    (rooms:∀i,(C₀.room i:Set Q₀)=(book.log i).source)(reads:∀i,C₀.depth i=fun q=>(book.log i q).1)
    (a:Option I→ℝ)(L₀:(ℝ×(ℝ×ℝ))≃L[ℝ]SpaceModel)
    (domains:C30RTod5AllActualCofinalFillingDomainsAndTheirLiteralSignedSwitchScales C₀ book a L₀)
    (k:OpenPartialHomeomorph Q₀ SpaceModel)(eAF:OpenPartialHomeomorph Q₀ (ℝ×ActualEndUnitSphere))(rAF:ℝ)
    (harmonic:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF rAF)
    (harmRead:∀q∈eAF.source,(eAF q).1=Real.log ‖k q‖)
    (sameAF:(book.log none).source=eAF.source)(axisAF:∀q,(book.log none q).1=(eAF q).1)
    (κ:I→ℝ)(gravity:∀i,0≤κ i)
    (clock:∃r>0,∃α>0,∀ρ:I→ℝ,(∀i,ρ i∈Ioo (0:ℝ) r)→
       let Z:=⋃i:I,Set.range (fun y:Y i=>(book.log (some i)).symm (-Real.log (ρ i),y))
       IsCompact Z ∧ ∀q∈Z,∀p:Q₀,q∈(extChartAt CutModel p).source→∀s∈Icc (0:ℝ) 1,
         α≤graphActualClockSquare (c30rGSharpFromOriginal N Q p s) (axisRead 0) (c30rTod5OriginalLiftAt H p q 0))
    (floorL:∀i,0<κ i→∃r>0,∃a>0,∀ρ∈Ioo (0:ℝ) r,∀p∈(book.log (some i)).source,
          (book.log (some i) p).1= -Real.log ρ→∀s∈Icc (0:ℝ) 1,∀w:Q₀→ℝ,a≤(c30rPhysicalReadout N Q s w p).2.1):
    let native:=fun (n:ℕ)(p:Q₀)=>(c30rTod2OriginalStationaryComparisonL N Q (s n) ((P n).symm (P n p)))^(1/3:ℝ)/
        Real.sqrt (actualFillingCenteredNativePressure (A n) ((F n).nativeSharp (s n)) 0 (P n p) (u n∘((A n).chart (P n p)).symm))
    let smoothC:=fun (n:ℕ)(p:B n)=>contMDiffOn_iff_contDiffOn.mp ((sol n).1.comp_contMDiffOn (ac n p))
    let uc:∀n (p:B n),ContDiffOn ℝ 2 (u n∘((A n).chart p).symm) ((A n).chart p).target:=fun n p=>(smoothC n p).of_le (by simp)
    let Rg:=fun n=>((F n).nativeSharp (s n)).registerSameHeight 0 (u n) (uc n) (sol n).2.2.1
    let jet:=fun (p:Q₀) (v:Q₀→ℝ)=>actualGraphFullJetDisplay (c30rNativeHeight H v p) (c30rModelCenter H p)
    (∀i (η:ℝ),0<η→∃r>0,∀ρ∈Ioo (0:ℝ) r,∃m≥0,∀ᶠn in atTop,∀p∈(book.log (some i)).source,
      (book.log (some i) p).1= -Real.log ρ→|native n p|≤η ∧
      |(Rg n).writtenFixedComparisonAngle (fun _=>0) (P n p) ((A n).chart (P n p) (P n p))|≤m ∧
      (κ i=0→c30rOriginalF H (N.product (0,p)).val≤1/2))→
    ∃(seq:ℕ→ℕ)(w:C30RBase H→ℝ)(σ:C30RBase H→H.actualOutsideOpen),
      StrictMono seq ∧ ContMDiff CutModel RModel ∞ w ∧ w q₀=0 ∧ ContMDiff CutModel STModel ∞ σ ∧
      (∀p,σ p=N.product (w p,p) ∧ H.actualOrbitProjection (σ p)=p ∧
        c30rZeroPhysicalGraphLaw N Q p (c30rNativeHeight H w p) ∧
        c30rZeroMeasuredSectionAt N Q p (c30rNativeHeight H w p) ∧
        c30rZeroIntrinsicGeometryAt N Q p (c30rNativeHeight H w p) ∧
        Tendsto (fun n=>u (seq n) (P (seq n) p)) atTop (𝓝 (w p)) ∧
        Tendsto (fun n=>jet p (fun x=>u (seq n) (P (seq n) x))) atTop (𝓝 (jet p w)) ∧
        Tendsto (fun n=>native (seq n) p) atTop
          (𝓝 (c30rTod6UncutZeroUnitBaseKillingLapse N Q p (c30rNativeHeight H w p)))) ∧
      ∀ (i:I) (ε:ℝ),0<ε→∃b>a (some i),∀p∈(book.log (some i)).source,b≤((book.log (some i)) p).1→
        let a:=c30rPhysicalReadout N Q 0 w p
        |c30rScaledPhysicalLapse 0 a.2.1 a.2.2|<ε := by
  classical
  intro native us uc roots jet measured
  have sep:Pairwise (Disjoint on fun i=>(book.log i).source):=by
    intro i j ij
    change Disjoint (book.log i).source (book.log j).source
    rw [←rooms i,←rooms j]
    exact C₀.separate i j ij
  have raw₀(p:Q₀):c30rOldKillingNormAtBase N p<1:=by
    change c30rOriginalF H (c30rSourceRoom N p (c30rBaseOrigin H p))<1
    rw [c30rStationaryBaseEventReallyZero N p]
    exact raw _ (N.product (0,p)).property
  obtain ⟨r₁,r₁p,α,αp,aff⟩:=clock
  choose r₂ r₂p ang using fun i=>measured i 1 zero_lt_one
  obtain ⟨zAF,_,outerMark⟩:=c30rTod6_the_full_timelike_original_harmonic_sphere_and_only_the_original_inner_marks_partition_the_real_boundary_of_every_genuine_cut_above_one_early_depth N N Q k eAF rAF 0 harmonic harmRead book.log none sameAF axisAF sep raw₀
  let b0(n:ℕ)(i:Option I):ℝ:=max (C₀.start i) (max (book.base i) (a i))+(n:ℝ)+1
  let c0(n:ℕ)(i:Option I):ℝ:=b0 n i+1+Real.log 8+1
  let lower(t:ℕ)(i:Option I):ℝ:=max (C₀.start i+(t:ℝ)) zAF
  let want(i:I):ℝ:=min r₁ (r₂ i)
  have acceptable(i:I):0<want i:=lt_min r₁p (r₂p i)
  have cutTable(t:ℕ):=c30rTod5_the_same_actual_comparison_core_meets_the_outer_radius_and_all_inner_radius_thresholds_before_selecting_its_late_filled_double
       C₀ book rooms reads a L₀ domains (lower t) ∅ isCompact_empty 1 zero_lt_one want acceptable
  choose idx φ cap info using cutTable
  let c(t:ℕ):Option I→ℝ:=c0 (idx t)
  let K(t:ℕ):Set Q₀:=c30rTod5SameOriginalCut book.log (c t)
  let Kout(t:ℕ):Set Q₀:=range (fun y:ActualEndUnitSphere=>k.symm (Real.exp (c t none) • y.val))
  have kc(t:ℕ):IsCompact (K t):=(cap t).compactCut
  have deep(t:ℕ)(i:Option I):lower t i<c t i:=((info t).2.1 i).2
  have cover(p:Q₀):∃t,p∈interior (K t):=by
    have ev(i:Option I):∀ᶠt:ℕ in atTop,(book.log i p).1<c t i:=by
      obtain ⟨l,hl⟩:=exists_nat_gt ((book.log i p).1-C₀.start i)
      filter_upwards [eventually_ge_atTop l] with t ht
      have order:(l:ℝ)≤(t:ℝ):=by exact_mod_cast ht
      have beyond:C₀.start i+(t:ℝ)<c t i:=(le_max_left _ _).trans_lt (deep t i)
      linarith only [order,hl,beyond]
    obtain ⟨t,inside⟩:=(Filter.eventually_all.mpr ev).exists
    let high(i:Option I):Set Q₀:={q:Q₀|q∈(book.log i).source ∧ c t i≤(book.log i q).1}
    have closed(i:Option I):IsClosed (high i):=(info t).2.2.2.2.2.1 i
    let O:Set Q₀:=⋂i,(high i)ᶜ
    have oo:IsOpen O:=isOpen_iInter_of_finite (fun i=>(closed i).isOpen_compl)
    have pO:p∈O:=mem_iInter.mpr (fun i hp=>(inside i).not_ge hp.2)
    refine ⟨t,mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (oo.mem_nhds pO) ?_)⟩
    intro q qo out
    obtain ⟨i,src,gt⟩:=mem_iUnion.mp out
    exact (mem_iInter.mp qo i) ⟨src,gt.le⟩
  choose O oo ko stay using fun t=>kept (K t) (kc t)
  choose H₀ hv using fun t=>height (K t) (kc t)
  choose start tail using fun t=>Filter.eventually_atTop.mp ((stay t).and (hv t))
  let h(t:ℕ):ℝ:=max 0 (H₀ t)
  have ps(t n:ℕ)(hn:start t≤n):O t⊆(P n).source:=(tail t n hn).1.1
  have hu(t n:ℕ)(hn:start t≤n)(q:Q₀)(qk:q∈K t):|u n (P n q)|≤h t:=
    ((tail t n hn).2 q qk).trans (le_max_right _ _)
  have read(t n:ℕ)(hn:start t≤n)(p:Q₀)(pk:p∈K t)(q:Q₀)(qo:q∈O t)(qe:q∈(extChartAt CutModel p).source):
      P n q∈((A n).chart (P n p)).source ∧ (A n).chart (P n p) (P n q)=(extChartAt CutModel p) q ∧
      ∀r∈Icc (d n) 1,∀t₀:ℝ,(F n).G r (P n p) ((extChartAt CutModel p) q)=
          c30rGSharpFromOriginal N Q p r (actualAxisRepack.symm (t₀,(extChartAt CutModel p) q)):=by
    obtain ⟨src,eq,field⟩:=reg n p q (ps t n hn (ko t pk)) (ps t n hn qo) qe
    refine ⟨src,eq,?_⟩
    intro r hr t₀
    exact ((F n).nativeSharpReadsAllOriginalMetricSlots r 0 (P n p) ((extChartAt CutModel p) q)).symm.trans (by
      simpa only [ActualFillingNativeADMAtlas.metricAt,actualFillingNativeADMRead,
        ContinuousLinearEquiv.apply_symm_apply] using field r hr t₀)
  have outer(t:ℕ):=outerMark (c t) ((le_max_right _ _).trans_lt (deep t none))
  have ws(t n:ℕ)(hn:start t≤n):ContMDiffOn CutModel RModel ∞ (fun p=>u n (P n p)) (O t):=
    (sol n).1.comp_contMDiffOn ((Psm n).mono (ps t n hn))
  apply c30rTod6_the_same_vanishing_parameter_fills_give_one_true_global_zero_section_all_its_original_jets_and_the_uniform_physical_lapse_trace_on_every_original_marked_end N Q T smooth readT future raw B A F d s dp sp lim C flow lor initial P q₀ u sol us Pi ac
    K O Kout start h cover kc oo ko (fun t=>(outer t).1) (fun t=>(outer t).2.1) (fun t=>(outer t).2.2.1) ps
    (fun _=>le_max_left _ _) hu ws read (fun t n hn q qk=>((tail t n hn).1.2 q (ko t qk)).le) ?_
    (fun i=>book.log (some i)) (fun i=>a (some i))
  · intro i η ηp
    obtain ⟨r,rp,late⟩:=measured i η ηp
    refine ⟨r,rp,?_⟩
    intro ρ hr p pe hp
    obtain ⟨m,_,data⟩:=late ρ hr
    exact data.mono (fun n d=>(d p pe hp).1)
  · intro i
    by_cases z:κ i=0
    · left
      refine ⟨r₂ i,r₂p i,?_⟩
      intro ρ hr p pe hp
      obtain ⟨_,_,data⟩:=ang i ρ hr
      obtain ⟨n,current⟩:=data.exists
      exact (current p pe hp).2.2 z
    · right
      obtain ⟨r,rp,a,ap,pay⟩:=floorL i (lt_of_le_of_ne (gravity i) (Ne.symm z))
      exact ⟨a,ap,r,rp,fun ρ hr p pe hp v=>pay ρ hr p pe hp 0 ⟨le_rfl,zero_le_one⟩ v⟩
  · intro t j hj w shift available
    obtain ⟨ell,ellp,_,onTile⟩:=available
    let foot(i:I)(y:Y i):Q₀:=(book.log (some i)).symm (c t (some i),y)
    let ρ(i:I):ℝ:=Real.exp (-(c t (some i)))
    have low(i:I):ρ i<want i:=(info t).2.2.2.1 i
    have eqρ(i:I): -Real.log (ρ i)=c t (some i):=by simp only [ρ,Real.log_exp,neg_neg]
    have price:=aff ρ (fun i=>⟨Real.exp_pos _,(low i).trans_le (min_le_left _ _)⟩)
    simp only [eqρ] at price
    have boundary:=(outer t).2.2.2.2 (φ t) (cap t) (info t).2.2.2.2.2.1
    have subset:(⋃i,range (foot i))⊆K t:=by
      intro q hp
      obtain ⟨i,y,rfl⟩:=mem_iUnion.mp hp
      exact ((info t).2.2.2.2.2.2.1 (some i) y).2.1
    have rim:(K t \ interior (K t)) \ Kout t⊆⋃i,range (foot i):=by
      intro q pq
      obtain ⟨i,ne,y,_,eq⟩:=(boundary q).mp pq
      cases i with
      | none=>exact (ne rfl).elim
      | some i=>exact mem_iUnion.mpr ⟨i,y,eq⟩
    apply c30rTod6_the_true_late_reference_angle_on_the_entire_remaining_boundary_of_a_comparison_core_is_paid_by_the_native_time_observations_of_its_actual_finitely_many_inner_spheres N Q raw foot (K t) (O t) (Kout t) price.1 (oo t) (ko t) subset rim B A F P (start t)
      (ps t) Pi ac s (fun n=>⟨(dp n).trans (sp n).1,(sp n).2⟩) (fun n=>P n q₀) u sol (h t) (hu t)
      (fun n hn p pk q qo eq=>⟨(read t n hn p pk q qo eq).1,(read t n hn p pk q qo eq).2.1,
          (read t n hn p pk q qo eq).2.2 _ (sp n)⟩) j hj shift (ws t j hj) α αp price.2
    · intro i
      obtain ⟨m,mp,late⟩:=ang i (ρ i) ⟨Real.exp_pos _,(low i).trans_le (min_le_right _ _)⟩
      refine ⟨m,mp,?_⟩
      filter_upwards [late] with n paid y
      have tr:=((info t).2.2.2.2.2.2.1 (some i) y)
      exact (paid (foot i y) ((book.log (some i)).map_target tr.1) ((congrArg Prod.fst tr.2.2).trans (eqρ i).symm)).2.1
    · exact ⟨ell,ellp,onTile⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_real_moving_roots_on_their_actual_retained_pages_have_one_uncut_positive_zero_section_and_all_its_physical_inner_traces_from_their_own_measured_marked_spheres
