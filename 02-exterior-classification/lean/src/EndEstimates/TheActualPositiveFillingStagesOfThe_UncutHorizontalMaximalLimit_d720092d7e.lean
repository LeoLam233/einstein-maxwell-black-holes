import C30RSeatSpin.OriginalPhysicalTheGenuineReadyPhaseStageCarriesOnlyItsSameNativeReceipts
import C30RTod6TheActualRetainedPositivePageOfEachAlreadyChosenSharpFillingPaysTheSameFixedTwoCausalEventsAndAllItsTruePositiveCompactHeightsAcrossShrinkingBands
import C30RTod6EveryActuallyAdmittedShrinkingFillingReachesOneUncutHorizontalMaximalSectionUsingTheMeasuredNativeSpheresOfItsOwnOriginalPhysicalRoster

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace Matrix MeasureTheory ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
universe um us ui uy
variable {M:Type um}{S:Type us}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local instance c30rTod6ExplicitRealStageOriginalChart : ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
local instance c30rTod6ExplicitRealStageOriginalManifold : IsManifold CutModel ∞ (C30RBase H):=H.actualOrbitIsManifold
local notation "Q₀" => C30RBase H


/-- The endpoint data consumed by the zero-parameter diagonal. The physical
phase-ready filling is the same original A/R/W/P carrying the old solution.
The universal contact region is exactly the fixed earlier comparison cut,
and the final late stage index may exceed any preassigned index. -/
def C30RTod6TheFixedBandStageContractOfTheSameOriginalDiagonal
    {M:Type*}{S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
    [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
    {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
    {I:Type*}[Fintype I][Fintype (Option I)]{Y:I→Type*}[∀i,TopologicalSpace (Y i)][∀i,CompactSpace (Y i)]
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (C:ActualGraphNativeLogClockCollars (C30RBase H) (Option I))
    (Bk:letI :ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace;C30RTod5ActualSharpFillingRimAtlas («Q»:=C30RBase H) Y)
    (G:letI : ∀i:Option I,ChartedSpace (C30RTod5SharpRimVectorModel i) (C30RTod5SharpRimAngle Y i):=Bk.ch;
      C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels
        (V:=C30RTod5SharpRimVectorModel (I:=I)) (C30RTod5SharpRimAngle Y))
    (L:(ℝ×(ℝ×ℝ))≃L[ℝ]SpaceModel)(old:Bool×C30RBase H)(term:Sigma (C30RTod5SharpRimAngle Y))
    (κ:I→ℝ)(J₀:∀i:I,ℝ→Y i→M)(δ:ℝ)(Kstar:Set (C30RBase H)):Prop:=
    letI:=H.actualOrbitChartedSpace
    let Q:=C30RBase H
    let Ix:=Option I
    let YA:=C30RTod5SharpRimAngle Y
    letI:∀i:Ix,ChartedSpace (C30RTod5SharpRimVectorModel i) (YA i):=Bk.ch
    ∃(m:Ix→ℝ)(tr:∀i:I,Y i→ℝ×ℝ×ℝ)(cCmp:Ix→ℝ)(φ:Ix→ℝ→ℝ)
      (Xcmp:C30RTod5SamePhysicalCutRadius Bk.log cCmp φ),
    let Kcmp:=c30rTod2ReadyActualPhaseCut Bk cCmp
    let b(n:ℕ)(i:Ix):ℝ:=max (C.start i) (max (Bk.base i) (m i))+(n:ℝ)+1
    let c(n:ℕ)(i:Ix):ℝ:=b n i+1+Real.log 8+1
    let G':=c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook G (fun k:Ix=>k.isSome) (fun | none => fun _=>0 | some i=>tr i)
    Kstar⊆Kcmp ∧ (∀i,m i<cCmp i) ∧
    (∀i y,Tendsto (fun t:ℝ=>let p:=J₀ i t y;(Qe.a p,Qe.b p,Qe.ψ p)) atTop (𝓝 (tr i y))) ∧
    (∀i (y:YA i),(cCmp i,y)∈(Bk.log i).target ∧ (Bk.log i).symm (cCmp i,y)∈Kcmp) ∧
    C30RTod5ActualCofinalPhysicalAnnularPriceOnOneFixedParameterBand N Bk m δ ∧
    ∃(h:Ix→ℝ)(q₀:Q)(Tcore:ℝ),0≤Tcore ∧
      ∀nmin:ℕ,∃n≥nmin,∃S:C30RTod2ReadyActualPhase N Qe Bk L δ old term κ G' (b n) (c n) h q₀ Tcore,
        let K:=c30rTod2ReadyActualPhaseCut Bk (c n)
        let d:=S.X.radius∘(Subtype.val:K→Q)
        let Cn:=S.A.closedWrittenDoubleCover.repackNative L
        let x₀:=actualFillingDoubleIncl d true ⟨q₀,S.reference⟩
        letI:=Cn.sameChartedSpace d
        letI:=Cn.sameDoubleIsManifold d
        (∀i,cCmp i<b n i) ∧ Kcmp⊆S.P.source ∧
        ∀r∈Icc δ (1:ℝ),∃u,C30RTod5ActualNormalizedSharpZero S.F x₀ r u ∧
          ∀x∈S.P '' Kcmp,0<c30rTod5NativeSharpContactGap S.F
            (fun s x=>c30rTod2OriginalStationaryComparisonL N Qe s (S.P.symm x)) r u x


private theorem recenterThisTrueNativeStage6 {D:Type*}[TopologicalSpace D][ChartedSpace SpaceModel D]
    (A:ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A)(s:ℝ)(start fixed:D)(u:D→ᵇℝ)
    (un:C30RTod5ActualNormalizedSharpZero F start s u):
    ∃v:D→ᵇℝ,C30RTod5ActualNormalizedSharpZero F fixed s v ∧ (∀p,v p=u p-u fixed) ∧
      ∀(L:ℝ→D→ℝ)(p:D),c30rTod5NativeSharpContactGap F L s v p=c30rTod5NativeSharpContactGap F L s u p:=by
  let v:D→ᵇℝ:=u-BoundedContinuousFunction.const D (u fixed)
  have slope:actualFillingNativeGraphSlope A v=actualFillingNativeGraphSlope A u:=by
    funext p x j
    change (fderiv ℝ (fun y:SpaceModel=>(u∘(A.chart p).symm) y-u fixed) (actualAxisRepack x).2) (endUnitAxis j)=(fderiv ℝ (u∘(A.chart p).symm) (actualAxisRepack x).2) (endUnitAxis j)
    rw [fderiv_sub_const]
  have rs:actualFillingCompactADMPhysicalResidual A (F.nativeSharp s) 0 v=actualFillingCompactADMPhysicalResidual A (F.nativeSharp s) 0 u:=by
    unfold actualFillingCompactADMPhysicalResidual
    rw [slope]
  refine ⟨v,⟨un.1.sub contMDiff_const,sub_self _,?_,rs.trans un.2.2.2⟩,fun _=>rfl,?_⟩
  · unfold ActualFillingNativeADMAtlas.pressureAdmissible
    rw [slope]
    exact un.2.2.1
  · intro L p
    have pp:actualFillingCenteredNativePressure A (F.nativeSharp s) 0 p (v∘(A.chart p).symm)=
        actualFillingCenteredNativePressure A (F.nativeSharp s) 0 p (u∘(A.chart p).symm):=by
      change stationaryGraphPressure ((F.nativeSharp s).metricAt 0 p) (actualFillingNativeGraphSlope A v p) _=
        stationaryGraphPressure ((F.nativeSharp s).metricAt 0 p) (actualFillingNativeGraphSlope A u p) _
      rw [slope]
    unfold c30rTod5NativeSharpContactGap
    rw [pp]

section ActualDiagonalChoice
variable {I:Type ui}[Fintype I][Fintype (Option I)]{Y:I→Type uy}[∀i,TopologicalSpace (Y i)][∀i,CompactSpace (Y i)]
local notation "Ix" => Option I
local notation "YA" => C30RTod5SharpRimAngle Y
local notation "NV" => C30RTod5SharpRimVectorModel (I:=I)
local notation "Ω" => (ℝ×ℝ)
private abbrev fixedActualBandThreshold6
    (C:ActualGraphNativeLogClockCollars Q₀ Ix)(B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q₀) Y)
    (m:Ix→ℝ)(n:ℕ)(i:Ix):ℝ:=max (C.start i) (max (B.base i) (m i))+(n:ℝ)+1
private abbrev fixedActualCutThreshold6 (b:Ix→ℝ)(i:Ix):ℝ:=b i+1+Real.log 8+1

/-- One stage selected *after* its positive band and its undisplaced original comparison
compact. The native index and table of thresholds may change; the exterior, true traces,
and physical orbit clock remain the specified ones. -/
structure C30RTod6OnePhysicallyChosenDiagonalStage
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (C:ActualGraphNativeLogClockCollars Q₀ Ix)(B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q₀) Y)
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(old:Bool×Q₀)(term:Sigma YA)(κ:I→ℝ)
    (G':letI:∀i:Ix,ChartedSpace (NV i) (YA i):=B.ch;C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=NV) YA)
    (δ:ℝ) where
  floor:Ix→ℝ
  number:ℕ
  early:Ix→ℝ
  origin:Q₀
  duration:ℝ
  physical:C30RTod2ReadyActualPhase N Q B L δ old term κ G' (fixedActualBandThreshold6 C B floor number)
      (fixedActualCutThreshold6 (fixedActualBandThreshold6 C B floor number)) early origin duration


/-- The strictly cofinal native indices can be chosen at the same time as
strict contact on *prescribed* original compact sets. All cap tables are
identified by the Hausdorff limit of the same original Ernst triple. -/
theorem c30rTod6_every_true_positive_parameter_branch_on_its_actual_phase_roster_pays_one_recentered_vanishing_stage_family_on_the_given_unchanged_book
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (C:ActualGraphNativeLogClockCollars Q₀ Ix)(book:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q₀) Y)
    (room:∀i,(C.room i:Set Q₀)=(book.log i).source)(clock:∀i,C.depth i=fun q=>(book.log i q).1)
    (a:Ix→ℝ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
    (domains:C30RTod5AllActualCofinalFillingDomainsAndTheirLiteralSignedSwitchScales C book a L)
    (κ:I→ℝ)(old:Bool×Q₀)(term:Sigma YA)(J₀:∀i:I,ℝ→Y i→M)
    (G:letI:∀i:Ix,ChartedSpace (NV i) (YA i):=book.ch;C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=NV) YA)
    (tr:∀i:I,Y i→ℝ×ℝ×ℝ)
    (limit:∀i y,Tendsto (fun v:ℝ=>let p:=J₀ i v y;(Q.a p,Q.b p,Q.ψ p)) atTop (𝓝 (tr i y)))
    (base:Q₀)(δ s:ℕ→ℝ)(sr:∀j,s j∈Icc (δ j) 1)
    (supplies:∀(j:ℕ)(Kstar:Set Q₀),IsCompact Kstar→C30RTod6TheFixedBandStageContractOfTheSameOriginalDiagonal
        N Q C book G L old term κ J₀ (δ j) Kstar):
    letI:∀i:Ix,ChartedSpace (NV i) (YA i):=book.ch
    let G':=c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook G (fun i:Ix=>i.isSome) (fun | none => fun _=>0 | some i=>tr i)
    let Stage:=fun j=>C30RTod6OnePhysicallyChosenDiagonalStage N Q C book L old term κ G' (δ j)
    let b:=fun j (t:Stage j)=>fixedActualBandThreshold6 C book t.floor t.number
    let K:=fun j (t:Stage j)=>c30rTod2ReadyActualPhaseCut book (fixedActualCutThreshold6 (b j t))
    let d:=fun j (t:Stage j)=>t.physical.X.radius∘(Subtype.val:K j t→Q₀)
    let V:=fun j (t:Stage j)=>ActualFillingDouble (d j t)
    let Δ:=fun j (t:Stage j)=>t.physical.A.closedWrittenDoubleCover.repackNative L
    letI(j:ℕ)(t:Stage j):ChartedSpace SpaceModel (V j t):=(Δ j t).sameChartedSpace (d j t)
    letI(j:ℕ)(t:Stage j):IsManifold CutModel ∞ (V j t):=(Δ j t).sameDoubleIsManifold (d j t)
    let gap:=fun j (t:Stage j) (u:V j t→ᵇℝ) x=>c30rTod5NativeSharpContactGap t.physical.F
          (fun r y=>c30rTod2OriginalStationaryComparisonL N Q r (t.physical.P.symm y)) (s j) u x
    ∃ts:∀j,Stage j,StrictMono (fun j=>(ts j).number) ∧ (∀i,Tendsto (fun j=>b j (ts j) i) atTop atTop) ∧
       ∃u:∀j,V j (ts j)→ᵇℝ,
         (∀j,base∈(ts j).physical.P.source ∧ C30RTod5ActualNormalizedSharpZero (ts j).physical.F ((ts j).physical.P base) (s j) (u j)) ∧
         ∀E:Set Q₀,IsCompact E→∃O:Set Q₀,IsOpen O ∧ base∈O ∧ E⊆O ∧
           ∀ᶠj in atTop,O⊆(ts j).physical.P.source ∧ ∀p∈O,0<gap j (ts j) (u j) ((ts j).physical.P p):=by
  classical
  letI:∀i:Ix,ChartedSpace (NV i) (YA i):=book.ch
  intro G' Stage b K d V Δ
  letI(j:ℕ)(t:Stage j):ChartedSpace SpaceModel (V j t):=(Δ j t).sameChartedSpace (d j t)
  letI(j:ℕ)(t:Stage j):IsManifold CutModel ∞ (V j t):=(Δ j t).sameDoubleIsManifold (d j t)
  intro gap
  let b₀(n:ℕ)(i:Ix):=max (C.start i) (max (book.base i) (a i))+(n:ℝ)+1
  let c₀(n:ℕ)(i:Ix):=b₀ n i+1+Real.log 8+1
  have physicalCuts:∀j:ℕ,∃n:ℕ,∃f:Ix→ℝ→ℝ,∃X:C30RTod5SamePhysicalCutRadius book.log (c₀ n) f,
      base∈c30rTod5SameOriginalCut book.log (c₀ n) ∧ ∀i:Ix,C.start i+(j:ℝ)<c₀ n i:=by
    intro j
    obtain ⟨n,f,X,hr⟩:=c30rTod5_the_same_actual_comparison_core_meets_the_outer_radius_and_all_inner_radius_thresholds_before_selecting_its_late_filled_double
      C book room clock a L domains (fun i=>C.start i+(j:ℝ)) {base} isCompact_singleton 1 zero_lt_one (fun _=>1) (fun _=>zero_lt_one)
    exact ⟨n,f,X,hr.1 (mem_singleton base),fun i=>(hr.2.1 i).2⟩
  choose idx φ cap info using physicalCuts
  let Kₑ(j:ℕ):Set Q₀:=c30rTod5SameOriginalCut book.log (c₀ (idx j))
  have kc(j:ℕ):IsCompact (Kₑ j):=(cap j).compactCut
  let original:=fun j (t:Stage j)=>actualFillingDoubleIncl (d j t) true ⟨t.origin,t.physical.reference⟩
  let ready(j:ℕ)(t:Stage j):Prop:=Kₑ j⊆t.physical.P.source ∧
     ∃u:V j t→ᵇℝ,C30RTod5ActualNormalizedSharpZero t.physical.F (original j t) (s j) u ∧
         ∀x∈t.physical.P '' Kₑ j,0<gap j t u x
  have selectable(j floor:ℕ):∃t:Stage j,floor≤t.number ∧ ready j t:=by
    obtain ⟨m,tj,cut,f,X,inside,_,marks,_,_,early,origin,T,_,later⟩:=supplies j (Kₑ j) (kc j)
    have et:tj=tr:=by funext i y;exact tendsto_nhds_unique (marks i y) (limit i y)
    subst tj
    obtain ⟨n,large,S,_,kept,atBand⟩:=later floor
    obtain ⟨u,sol,contact⟩:=atBand (s j) (sr j)
    let t:Stage j:=⟨m,n,early,origin,T,S⟩
    refine ⟨t,large,inside.trans kept,u,sol,?_⟩
    intro x hx
    obtain ⟨q,hq,eq⟩:=hx
    exact contact x ⟨q,inside hq,eq⟩
  choose pick hp using selectable
  let ts:(j:ℕ)→Stage j:=Nat.rec (pick 0 0) (fun j z=>pick (j+1) (z.number+1))
  have mono:StrictMono (fun j=>(ts j).number):=strictMono_nat_of_lt_succ (fun j=>Nat.lt_of_succ_le (hp (j+1) ((ts j).number+1)).1)
  have chosen(j:ℕ):ready j (ts j):=by
    cases j with
    | zero=>exact (hp 0 0).2
    | succ j=>exact (hp (j+1) ((ts j).number+1)).2
  have grow(i:Ix):Tendsto (fun j=>b j (ts j) i) atTop atTop:=by
    apply tendsto_atTop.2
    intro top
    obtain ⟨n,gt⟩:=exists_nat_gt (top-C.start i)
    filter_upwards [mono.tendsto_atTop.eventually (eventually_ge_atTop n)] with j hn
    have hn':(n:ℝ)≤((ts j).number:ℝ):=by exact_mod_cast hn
    change top≤max (C.start i) (max (book.base i) ((ts j).floor i))+((ts j).number:ℝ)+1
    linarith only [gt,hn',le_max_left (C.start i) (max (book.base i) ((ts j).floor i))]
  have solv(j:ℕ):∃u:V j (ts j)→ᵇℝ,C30RTod5ActualNormalizedSharpZero (ts j).physical.F (original j (ts j)) (s j) u ∧
         ∀x∈(ts j).physical.P '' Kₑ j,0<gap j (ts j) u x:=(chosen j).2
  choose u zero using solv
  have centered(j:ℕ):∃v:V j (ts j)→ᵇℝ,C30RTod5ActualNormalizedSharpZero (ts j).physical.F ((ts j).physical.P base) (s j) v ∧
        ∀x,gap j (ts j) v x=gap j (ts j) (u j) x:=by
    obtain ⟨v,sol,_,same⟩:=recenterThisTrueNativeStage6 (ts j).physical.A' (ts j).physical.F (s j)
      (original j (ts j)) ((ts j).physical.P base) (u j) (zero j).1
    exact ⟨v,sol,same _⟩
  choose v centeredInfo using centered
  refine ⟨ts,mono,grow,v,fun j=>⟨(chosen j).1 (info j).1,(centeredInfo j).1⟩,?_⟩
  intro E Ec
  obtain ⟨n₀,foot⟩:=(domains.2 (insert base E) (Ec.insert base)).exists
  obtain ⟨O,Oo,KO,_,oldBound⟩:=foot
  let bound(i:Ix):ℝ:=max (C.start i) (max (book.base i) (a i))+(n₀:ℝ)+1
  have large(i:Ix):∃m:ℕ,bound i-C.start i<(m:ℝ):=exists_nat_gt _
  choose m mLarge using large
  refine ⟨O,Oo,KO (mem_insert _ _),fun x hx=>KO (mem_insert_of_mem _ hx),?_⟩
  filter_upwards [eventually_ge_atTop (Finset.univ.sup m)] with j hj
  have fits:O⊆Kₑ j:=by
    intro q qo out
    obtain ⟨i,qs,deeper⟩:=mem_iUnion.mp out
    have ij:m i≤j:=(Finset.le_sup (s:=Finset.univ) (f:=m) (Finset.mem_univ i)).trans hj
    have ij':(m i:ℝ)≤(j:ℝ):=by exact_mod_cast ij
    have capped:(book.log i q).1<bound i:=oldBound q qo i qs
    change c₀ (idx j) i<(book.log i q).1 at deeper
    linarith only [capped,deeper,(info j).2 i,mLarge i,ij']
  refine ⟨fits.trans (chosen j).1,?_⟩
  intro q qo
  exact lt_of_lt_of_eq ((zero j).2 _ ⟨q,fits qo,rfl⟩) ((centeredInfo j).2 _).symm

end ActualDiagonalChoice
private theorem oneTrueOuterObserverInActualStage6 {B:Type*}[TopologicalSpace B]
    (A:ActualSpatialMetricAtlas B)(F:C30RTod5ActualSameFillingSharpFamily A)(r:ℝ)
    (U:C30RTod5PhysicalFutureAffineColumn A F r)(anchor:∃p,let y:=A.chart p p;let G:=F.G r p y
      U.v p y=c30rTod5ActualUnitTimeSpatialColumn G ∧ (G⁻¹) 0 0<0 ∧ G 0 0<0):
    ∃p:B,let y:=A.chart p p;let G:=(F.nativeSharp r).metricAt 0 p;let z:=actualFillingNativeADMRead p y
      let W:=actualAxisRepack.symm ((1:ℝ),U.v p y)
      chartB G z (eAxis 0) (eAxis 0)<0 ∧ chartB G z W (eAxis 0)<0:=by
  obtain ⟨p,atP⟩ := anchor
  refine ⟨p,?_⟩
  let y:=A.chart p p
  let G:=(F.nativeSharp r).metricAt 0 p
  let z:=actualFillingNativeADMRead p y
  let W:=actualAxisRepack.symm ((1:ℝ),U.v p y)
  have inside:y∈(A.chart p).target:=(A.chart p).map_source (A.memSource p)
  have metr:G z=F.G r p y:=F.nativeSharpReadsAllOriginalMetricSlots r 0 p y
  have du:IsUnit (G z).det:=by rw [metr]; exact isUnit_iff_ne_zero.mpr (F.negative r p y inside).ne
  have sy:(G z).transpose=G z:=by rw [metr]; exact F.symmetric r p y inside
  have raw:((G z)⁻¹) 0 0<0 ∧ G z 0 0<0:=by
    rw [metr]
    exact atP.2
  have w0:W=actualAxisRepack.symm ((1:ℝ),c30rTod5ActualUnitTimeSpatialColumn (G z)):=by
    change actualAxisRepack.symm ((1:ℝ),U.v p y)=_
    rw [metr,atP.1]
  have sq:chartB G z (eAxis 0) (eAxis 0)=G z 0 0:=by rw [chartB_eval]; simp [eAxis]
  have pair:=c30rTod5_actual_unit_time_column_pairs_as_the_original_clock_not_as_the_Killing_vector G z du raw.1.ne (eAxis 0)
  have sm:chartB G z W (eAxis 0)=chartB G z (eAxis 0) W:=
    c30rLead14_written_symm_of_same_matrix G z W (eAxis 0)
      (fun i j=>(congrArg (fun m : Matrix Ix4 Ix4 ℝ=>m i j) sy).symm)
  refine ⟨sq.trans_lt raw.2,?_⟩
  change chartB G z W (eAxis 0)<0
  rw [sm,w0,pair]
  exact div_neg_of_pos_of_neg (show 0<(eAxis 0) 0 by simp [eAxis]) raw.1


/-- Fix the original compact and the normalization orbit first. Each late stage
contains the entire footprint of the same two causal paths, so the height
constant is independent of any end-price or limiting horizontal section. -/
theorem c30rTod6_each_compact_of_the_original_orbit_space_pays_its_uniform_height_on_the_same_retained_actual_shrinking_stages_before_any_end_estimate_or_limit_is_assumed
    {I:Type ui}[Fintype I][Fintype (Option I)]{Y:I→Type uy}[∀i,TopologicalSpace (Y i)][∀i,CompactSpace (Y i)]
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (raw:∀x∈H.outside,c30rOriginalF H x<1)
    (book:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q₀) Y)
    (L₀:(ℝ×(ℝ×ℝ))≃L[ℝ]SpaceModel)(κ:I→ℝ)
    (z:H.FarLabel)(zD:H.selectedEnd.ι z.val∈H.outside)
    (calm:let q:=H.actualOrbitProjection ⟨H.selectedEnd.ι z.val,zD⟩;let x:=(N.product (0,q)).val;H.g x (H.T x) (H.T x)<0)
    (δ s:ℕ→ℝ)(dp:∀n,0≤δ n)(sp:∀n,s n∈Icc (δ n) 1)
    (G':letI:∀j:Option I,ChartedSpace (C30RTod5SharpRimVectorModel j) (C30RTod5SharpRimAngle Y j):=book.ch;ℕ→C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels
      (V:=C30RTod5SharpRimVectorModel (I:=I)) (C30RTod5SharpRimAngle Y))
    (old:Bool×Q₀)(term:Sigma (C30RTod5SharpRimAngle Y))(b c h:ℕ→Option I→ℝ)(origin:ℕ→Q₀)(Tcore:ℕ→ℝ)
    (st:∀n,C30RTod2ReadyActualPhase N Q book L₀ (δ n) old term κ (G' n) (b n) (c n) (h n) (origin n) (Tcore n))
    (q₀:Q₀):
    let K(n:ℕ):Set Q₀:=c30rTod2ReadyActualPhaseCut book (c n)
    let d:=fun n=>(st n).X.radius ∘ (Subtype.val:K n→Q₀)
    let B(n:ℕ):=ActualFillingDouble (d n)
    let C:=fun n=>(st n).A.closedWrittenDoubleCover.repackNative L₀
    letI(n:ℕ):ChartedSpace SpaceModel (B n):=(C n).sameChartedSpace (d n)
    letI(n:ℕ):IsManifold CutModel ∞ (B n):=(C n).sameDoubleIsManifold (d n)
    let A:∀n,ActualSpatialMetricAtlas (B n):=fun n=>(st n).A'
    let F:∀n,C30RTod5ActualSameFillingSharpFamily (A n):=fun n=>(st n).F
    let P:∀n,OpenPartialHomeomorph Q₀ (B n):=fun n=>(st n).P
    ∀(u:∀n,B n→ᵇℝ)(sol:∀n,C30RTod5ActualNormalizedSharpZero (F n) (P n q₀) (s n) (u n)),
    (∀E:Set Q₀,IsCompact E→∀ᶠn in atTop,E⊆(P n).source)→
    ∀E:Set Q₀,IsCompact E→∃a:ℝ,∀ᶠn in atTop,∀p∈E,|u n (P n p)|≤a:=by
  classical
  intro K d B C
  letI(n:ℕ):ChartedSpace SpaceModel (B n):=(C n).sameChartedSpace (d n)
  letI(n:ℕ):IsManifold CutModel ∞ (B n):=(C n).sameDoubleIsManifold (d n)
  intro A F P u sol kept
  letI:T2Space Q₀:=H.actualOutsideOrbitT2
  letI:SecondCountableTopology Q₀:=H.actualOutsideOrbitSecondCountable
  letI(n:ℕ):CompactSpace (K n):=isCompact_iff_compactSpace.mp (st n).X.compactCut
  letI(n:ℕ):ConnectedSpace (K n):=isConnected_iff_connectedSpace.mp (st n).X.connectedCut
  letI(n:ℕ):CompactSpace (B n):=actualFillingDouble_compact (d n) (st n).A.dcont
  letI(n:ℕ):ConnectedSpace (B n):=actualFillingDouble_connected (d n) (st n).A.dcont (st n).X.nonemptyRim
  letI(n:ℕ):T2Space (B n):=inferInstanceAs (T2Space (ActualFillingDouble (d n)))
  letI(n:ℕ):SecondCountableTopology (B n):=inferInstanceAs (SecondCountableTopology (ActualFillingDouble (d n)))
  intro E Ec
  let U₀:Set Q₀:=insert q₀ E
  have Uc:IsCompact U₀:=Ec.insert q₀
  obtain ⟨core⟩:=c30rTod5_the_fixed_actual_zero_core_has_one_original_causal_window_before_all_cutoffs N U₀ Uc z.val z.property
  letI:CompactSpace core.tube:=isCompact_iff_compactSpace.mp core.compact
  let qz:=H.actualOrbitProjection ⟨H.selectedEnd.ι z.val,zD⟩
  let tube:core.tube→H.actualOutsideOpen:=fun x=>⟨x.val,core.exterior x.property⟩
  have tc:Continuous tube:=continuous_subtype_val.subtype_mk (fun x=>core.exterior x.property)
  have pc:Continuous (H.actualOrbitProjection∘tube):=H.actualOrbitProjection_smooth.continuous.comp tc
  let Foot:Set Q₀:=(U₀∪({qz}:Set Q₀))∪range (H.actualOrbitProjection∘tube)
  have footCompact:IsCompact Foot:=(Uc.union isCompact_singleton).union (isCompact_range pc)
  have later:=kept Foot footCompact
  let xl:H.actualOutsideOpen:=⟨H.flow.eval core.a (H.selectedEnd.ι z.val),H.outside_stationary core.a zD⟩
  let xr:H.actualOutsideOpen:=⟨H.flow.eval core.b (H.selectedEnd.ι z.val),H.outside_stationary core.b zD⟩
  let T₀:=|(N.product.symm xl).1|+|(N.product.symm xr).1|
  refine ⟨2*T₀,?_⟩
  filter_upwards [later] with n present
  have keptF:Foot⊆(P n).source:=present
  have uIn:U₀⊆(P n).source:=fun _ hp=>keptF (Or.inl (Or.inl hp))
  have zIn:qz∈(P n).source:=keptF (Or.inl (Or.inr (mem_singleton qz)))
  have tIn:∀x (h:x∈core.tube),H.actualOrbitProjection ⟨x,core.exterior h⟩∈(P n).source:=
    fun x h=>keptF (Or.inr ⟨⟨x,h⟩,rfl⟩)
  have levels:∀q∈(P n).source,∀i,q∈(book.log i).source→(book.log i q).1<b n i:=by
    intro q hq
    change q∈(st n).P.source at hq
    rw [(st n).source] at hq
    exact hq
  have plateau:=c30rTod6_the_original_clipped_radial_function_of_this_actual_truncation_is_one_on_its_whole_early_plateau
    book.log (c n) (st n).φ (st n).X
  have real:=c30rTod6_the_whole_real_positive_page_of_any_chosen_sharp_filling_carries_its_fixed_original_two_event_paths_and_bounds_every_recentered_root_on_the_same_physical_compact
    (I:=Option I) (K:=K n) (dₖ:=(st n).X.radius) (b:=b n) (D:=N) (Qe:=Q)
    (st n).X.continuousRadius plateau (st n).A L₀ (st n).R (δ n) (dp n) (st n).W old term (P n)
    (inferInstance:CompactSpace (B n)) (inferInstance:ConnectedSpace (B n))
    (inferInstance:T2Space (B n)) (inferInstance:SecondCountableTopology (B n)) (st n).ret
    (fun q h=>((st n).incl q h).1) levels (fun i=>⟨((st n).radial i).2.1,((st n).radial i).2.2.2.1⟩)
    (st n).sides (st n).switchInside raw U₀ z.val core uIn tIn zD zIn calm
    (st n).j (st n).valid (A n) (F n) (st n).U (st n).frameTag (st n).readAll (st n).joint (st n).lor (st n).observerFormula (st n).Uc
  intro p hp
  exact real.2.2 ⟨s n,sp n⟩ q₀ (mem_insert _ _) (u n) (sol n) p (mem_insert_of_mem _ hp)

/-- Each index may choose a different parameter band, comparison cut and original cap
table.  On these very stages the retained physical time reader, spatial charts,
positive time hand and a common height on every *fixed* original compact follow
from the installed physical data.  The finite stages are never required to have
a solution at zero. Their single s→0 limit is taken on the original quotient. -/
theorem c30rTod6_the_same_actual_phase_ready_positive_filling_stages_generate_their_unscaled_compact_heights_and_all_their_native_time_and_metric_inputs_for_one_final_uncut_physical_section
    {I:Type ui}[Fintype I][Fintype (Option I)]{Y:I→Type uy}[∀i,TopologicalSpace (Y i)][∀i,CompactSpace (Y i)]
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (T:M→ℝ)(smooth:ContMDiffOn STModel RModel ∞ T H.outside)
    (readT:∀q:H.actualOutsideOpen,N.product.symm q=(T q.val,H.actualOrbitProjection q))
    (future:∀q∈H.outside,∀v:TVec q,FutureCausal H.g H.timeDirection q v→
      0<actualStationaryRealTangent (mfderiv STModel RModel T q v))
    (raw:∀x∈H.outside,c30rOriginalF H x<1)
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
          (book.log (some i) p).1= -Real.log ρ→∀s∈Icc (0:ℝ) 1,∀w:Q₀→ℝ,a≤(c30rPhysicalReadout N Q s w p).2.1)
    (z:H.FarLabel)(zD:H.selectedEnd.ι z.val∈H.outside)
    (calm:let q:=H.actualOrbitProjection ⟨H.selectedEnd.ι z.val,zD⟩;let x:=(N.product (0,q)).val;H.g x (H.T x) (H.T x)<0)
    (δ s:ℕ→ℝ)(dp:∀n,0≤δ n)(sp:∀n,s n∈Icc (δ n) 1)(lim:Tendsto s atTop (𝓝 0))
    (G':letI:∀j:Option I,ChartedSpace (C30RTod5SharpRimVectorModel j) (C30RTod5SharpRimAngle Y j):=book.ch;ℕ→C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels
      (V:=C30RTod5SharpRimVectorModel (I:=I)) (C30RTod5SharpRimAngle Y))
    (old:Bool×Q₀)(term:Sigma (C30RTod5SharpRimAngle Y))(b c h:ℕ→Option I→ℝ)(origin:ℕ→Q₀)(Tcore:ℕ→ℝ)
    (st:∀n,C30RTod2ReadyActualPhase N Q book L₀ (δ n) old term κ (G' n) (b n) (c n) (h n) (origin n) (Tcore n))
    (q₀:Q₀):
    let K(n:ℕ):Set Q₀:=c30rTod2ReadyActualPhaseCut book (c n)
    let d:=fun n=>(st n).X.radius ∘ (Subtype.val:K n→Q₀)
    let B(n:ℕ):=ActualFillingDouble (d n)
    let C:=fun n=>(st n).A.closedWrittenDoubleCover.repackNative L₀
    letI(n:ℕ):ChartedSpace SpaceModel (B n):=(C n).sameChartedSpace (d n)
    letI(n:ℕ):IsManifold CutModel ∞ (B n):=(C n).sameDoubleIsManifold (d n)
    let A:∀n,ActualSpatialMetricAtlas (B n):=fun n=>(st n).A'
    let F:∀n,C30RTod5ActualSameFillingSharpFamily (A n):=fun n=>(st n).F
    let P:∀n,OpenPartialHomeomorph Q₀ (B n):=fun n=>(st n).P
    let ac:∀n (p:B n),ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ ((A n).chart p).symm ((A n).chart p).target:=by
      intro n p
      apply contMDiffOn_symm_of_mem_maximalAtlas
      change (st n).A'.chart p∈IsManifold.maximalAtlas CutModel ∞ (B n)
      rw [(st n).frameTag p]
      exact IsManifold.subset_maximalAtlas (I:=CutModel) (n:=∞) ⟨(st n).j p,rfl⟩
    ∀(u:∀n,B n→ᵇℝ)(sol:∀n,C30RTod5ActualNormalizedSharpZero (F n) (P n q₀) (s n) (u n)),
    (∀E:Set Q₀,IsCompact E→∃O:Set Q₀,IsOpen O ∧ E⊆O ∧
       ∀ᶠn in atTop,O⊆(P n).source ∧ ∀p∈O,0<c30rTod5NativeSharpContactGap (F n)
          (fun r x=>c30rTod2OriginalStationaryComparisonL N Q r ((P n).symm x)) (s n) (u n) (P n p))→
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
  intro K d B C
  letI(n:ℕ):ChartedSpace SpaceModel (B n):=(C n).sameChartedSpace (d n)
  letI(n:ℕ):IsManifold CutModel ∞ (B n):=(C n).sameDoubleIsManifold (d n)
  intro A F P ac u sol kept native smoothC uc Rg jet measured
  letI:T2Space Q₀:=H.actualOutsideOrbitT2
  letI:SecondCountableTopology Q₀:=H.actualOutsideOrbitSecondCountable
  letI(n:ℕ):CompactSpace (K n):=isCompact_iff_compactSpace.mp (st n).X.compactCut
  letI(n:ℕ):ConnectedSpace (K n):=isConnected_iff_connectedSpace.mp (st n).X.connectedCut
  letI(n:ℕ):CompactSpace (B n):=actualFillingDouble_compact (d n) (st n).A.dcont
  letI(n:ℕ):ConnectedSpace (B n):=actualFillingDouble_connected (d n) (st n).A.dcont (st n).X.nonemptyRim
  letI(n:ℕ):T2Space (B n):=inferInstanceAs (T2Space (ActualFillingDouble (d n)))
  letI(n:ℕ):SecondCountableTopology (B n):=inferInstanceAs (SecondCountableTopology (ActualFillingDouble (d n)))
  let obs(n:ℕ)(r:ℝ)(hr:r∈Icc (δ n) 1):C30RTod5PhysicalFutureAffineColumn (A n) (F n) r:=(st n).U ⟨r,hr⟩
  have flow(n:ℕ)(p:B n)(y:SpaceModel)(yy:y∈((A n).chart p).target):∃W:ℝ→SpaceModel,
      ContinuousOn W (Icc (δ n) 1) ∧ (∀r (R:r∈Icc (δ n) 1),(obs n r R).v p y=W r) ∧
      W 1=c30rTod5ActualUnitTimeSpatialColumn ((F n).G 1 p y) ∧
      ∀i j,ContinuousOn (fun r=>(F n).G r p y i j) (Icc (δ n) 1):=by
    let a:ℝ:=(st n).R.observerJoinCoefficient (((A n).chart p).symm y)
    let W:ℝ→SpaceModel:=fun r=>(1-a) • c30rTod5ActualUnitTimeSpatialColumn ((F n).G 1 p y)+
      a • c30rTod5ActualUnitTimeSpatialColumn ((F n).G r p y)
    have eq(r:Icc (δ n) (1:ℝ)):((st n).U r).v p y=W r.val:=(st n).observerFormula r p y
    refine ⟨W,?_,fun r hr=>eq ⟨r,hr⟩,?_,?_⟩
    · apply continuousOn_iff_continuous_restrict.mpr
      change Continuous (fun r:Icc (δ n) (1:ℝ)=>W r.val)
      rw [←funext eq]
      exact (st n).Uc p y yy
    · dsimp only [W];rw [←add_smul,sub_add_cancel,one_smul]
    · intro i j
      have input:ContinuousOn (fun r:ℝ=>(r,y)) (Icc (δ n) (1:ℝ)):=(continuous_id.prodMk continuous_const).continuousOn
      exact ((st n).joint p i j).continuousOn.comp input (fun r hr=>⟨hr,yy⟩)
  have initial(n:ℕ):∃p:B n,let y:=(A n).chart p p;let G:=((F n).nativeSharp (s n)).metricAt 0 p
      let z':=actualFillingNativeADMRead p y;let W:=actualAxisRepack.symm ((1:ℝ),(obs n (s n) (sp n)).v p y)
      chartB G z' (eAxis 0) (eAxis 0)<0 ∧ chartB G z' W (eAxis 0)<0:=by
    obtain ⟨p,hp⟩:=(st n).outer
    exact oneTrueOuterObserverInActualStage6 (A n) (F n) (s n) (obs n (s n) (sp n)) ⟨p,hp ⟨s n,sp n⟩⟩
  have retained(E:Set Q₀)(hE:IsCompact E):∀ᶠn in atTop,E⊆(P n).source:=by
    obtain ⟨O,_,incl,verified⟩:=kept E hE
    exact verified.mono (fun _ hn=>incl.trans hn.1)
  have height:∀E:Set Q₀,IsCompact E→∃a:ℝ,∀ᶠn in atTop,∀p∈E,|u n (P n p)|≤a:=
    c30rTod6_each_compact_of_the_original_orbit_space_pays_its_uniform_height_on_the_same_retained_actual_shrinking_stages_before_any_end_estimate_or_limit_is_assumed N Q raw book L₀ κ z zD calm δ s dp sp G' old term b c h origin Tcore st q₀ u sol retained
  exact c30rTod6_the_real_moving_roots_on_their_actual_retained_pages_have_one_uncut_positive_zero_section_and_all_its_physical_inner_traces_from_their_own_measured_marked_spheres
    N Q T smooth readT future raw B A F δ s dp sp lim obs flow (fun n r hr=>(st n).lor r hr) initial
    P q₀ u sol (fun n=>(st n).smoothP) (fun n=>(st n).smoothInverse) ac
    (fun n p q hp hq hchart=>(st n).reg p hp q hq hchart) kept height
    C₀ book rooms reads a L₀ domains k eAF rAF harmonic harmRead sameAF axisAF κ gravity clock floorL measured

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_same_actual_phase_ready_positive_filling_stages_generate_their_unscaled_compact_heights_and_all_their_native_time_and_metric_inputs_for_one_final_uncut_physical_section
#print axioms EMClassification.Tod4.c30rTod6_each_compact_of_the_original_orbit_space_pays_its_uniform_height_on_the_same_retained_actual_shrinking_stages_before_any_end_estimate_or_limit_is_assumed
#print axioms EMClassification.Tod4.c30rTod6_every_true_positive_parameter_branch_on_its_actual_phase_roster_pays_one_recentered_vanishing_stage_family_on_the_given_unchanged_book
