import C30RSeatSpin.OriginalPhysicalTheGenuineReadyPhaseStageCarriesOnlyItsSameNativeReceipts
import C30RTod6TheSameActualNondegenerateEndOfEveryShrinkingBandReceivesOneUniformTwoPageHeightFromItsOwnCausalCompactWithoutParametricHeightOrANewCap
import C30RTod6TheSameNondegenerateMeasuredSpherePaysBothUniformNativePricesOnEveryPositiveBandOfItsActualChangingCofinalFillings
import C30RTod6OneOriginalErnstTraceAndTheSameThreePositiveEndAngularPricesHoldAcrossEveryLateBandBeforeItsSharpParameterApproachesZero
namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace Matrix MeasureTheory ContinuousLinearMap
open Tod3.SpinObstruction.C30RSeatSpin
open C30RSeatEnds ClassificationInput WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
universe um us
variable {M:Type um}{S:Type us}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q₀" => C30RBase H
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local instance c30rTod6JointRetainedPositiveStageChart : ChartedSpace SpaceModel Q₀:=H.actualOrbitChartedSpace
local instance c30rTod6JointRetainedPositiveStageManifold : IsManifold CutModel ∞ Q₀:=H.actualOrbitIsManifold
private theorem extendHeightOverTheFiniteActualHead6
    {D:ℕ→Type*}[∀n,TopologicalSpace (D n)][∀n,CompactSpace (D n)][∀n,Nonempty (D n)]
    (u:∀n,D n→ᵇℝ)(E:∀n,Set (D n))(a:ℝ)
    (late:∀ᶠn in atTop,∀x∈E n,|u n x|≤a):
    ∃m≥0,∀n,∀x∈E n,|u n x|≤m:=by
  classical
  obtain ⟨N,tail⟩:=eventually_atTop.1 late
  let b(n:ℕ):ℝ:=‖u n‖
  have bp(n:ℕ):0≤b n:=norm_nonneg _
  have ub(n:ℕ)(x:D n):|u n x|≤b n:=by
    simpa only [Real.norm_eq_abs] using (u n).norm_coe_le_norm x
  let total:=∑j∈Finset.range N,b j
  have tp:0≤total:=Finset.sum_nonneg (fun j _=>bp j)
  refine ⟨max 0 a+total,add_nonneg (le_max_left _ _) tp,?_⟩
  intro n x hx
  by_cases hn:N≤n
  · exact ((tail n hn x hx).trans (le_max_right 0 a)).trans (le_add_of_nonneg_right tp)
  · have bn:b n≤total:=Finset.single_le_sum (fun j _=>bp j) (Finset.mem_range.mpr (lt_of_not_ge hn))
    exact ((ub n x).trans bn).trans (le_add_of_nonneg_left (le_max_left _ _))

variable (R₀:OriginalC30RSignedDegreeSection H)
local notation "I₀" => edgeComponents R₀.sectionSet
private abbrev c30rTod6PositiveMeasuredStageMarkedCarrier (R:OriginalC30RSignedDegreeSection H)(j:edgeComponents R.sectionSet):=↥j.val
local notation "Y₀" => c30rTod6PositiveMeasuredStageMarkedCarrier R₀
local notation "Idx" => Option I₀
local notation "Ang" => C30RTod5SharpRimAngle Y₀
local notation "Nov" => C30RTod5SharpRimVectorModel (I:=I₀)
private abbrev c30rTod6OriginalDefaultFiniteMeasureRoster {I:Type*}[Fintype I]:Fintype (Option I):=inferInstance
variable [Fintype (edgeComponents R₀.sectionSet)][rosterFinite:Fintype (Option (edgeComponents R₀.sectionSet))][∀i:(edgeComponents R₀.sectionSet),CompactSpace ((c30rTod6PositiveMeasuredStageMarkedCarrier R₀) i)]

/-- Both measurements on one actual positive member, after choosing any genuine
shrinking-band stages. The only height input is the compact oscillation of the
recentered roots on the original retained page; it is supplied by the same two
physical causal events. The conclusion holds on the whole sphere at once. -/
def C30RTod6TheGenuinePositiveStageMemberPaysItsTwoOriginalMeasurementsFromOnlyTheRetainedCompactOscillation
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (C:ActualGraphNativeLogClockCollars Q₀ (Option (edgeComponents R₀.sectionSet)))(book:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q₀) (c30rTod6PositiveMeasuredStageMarkedCarrier R₀))
 (G:letI:∀j:(Option (edgeComponents R₀.sectionSet)),ChartedSpace ((C30RTod5SharpRimVectorModel (I:=edgeComponents R₀.sectionSet)) j) ((C30RTod5SharpRimAngle (c30rTod6PositiveMeasuredStageMarkedCarrier R₀)) j):=book.ch;C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=(C30RTod5SharpRimVectorModel (I:=edgeComponents R₀.sectionSet))) (C30RTod5SharpRimAngle (c30rTod6PositiveMeasuredStageMarkedCarrier R₀)))
 (tr:∀j:(Option (edgeComponents R₀.sectionSet)),(C30RTod5SharpRimAngle (c30rTod6PositiveMeasuredStageMarkedCarrier R₀)) j→ℝ×ℝ×ℝ)(κ:(edgeComponents R₀.sectionSet)→ℝ)(i:(edgeComponents R₀.sectionSet)):Prop:=
 letI:∀j:(Option (edgeComponents R₀.sectionSet)),ChartedSpace ((C30RTod5SharpRimVectorModel (I:=edgeComponents R₀.sectionSet)) j) ((C30RTod5SharpRimAngle (c30rTod6PositiveMeasuredStageMarkedCarrier R₀)) j):=book.ch
 let G':=c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook G (fun j:(Option (edgeComponents R₀.sectionSet))=>j.isSome) tr
 ∀(L:(ℝ×Ω)≃L[ℝ]SpaceModel)(old:Bool×Q₀)(term:Sigma (C30RTod5SharpRimAngle (c30rTod6PositiveMeasuredStageMarkedCarrier R₀)))
  (δ s:ℕ→ℝ)(dp:∀n,0≤δ n)(sp:∀n,s n∈Icc (δ n) 1)
  (b c h:ℕ→(Option (edgeComponents R₀.sectionSet))→ℝ)(origin:ℕ→Q₀)(duration:ℕ→ℝ)
  (st:∀n,C30RTod2ReadyActualPhase N Qe book L (δ n) old term κ G' (b n) (c n) (h n) (origin n) (duration n)),
  Tendsto (fun n=>b n (some i)) atTop atTop →
  let K:=fun n=>c30rTod2ReadyActualPhaseCut book (c n)
  let d:=fun n=>(st n).X.radius∘(Subtype.val:K n→Q₀)
  let D:=fun n=>ActualFillingDouble (d n)
  let V:=fun n=>(st n).A.closedWrittenDoubleCover.repackNative L
  letI(n:ℕ):ChartedSpace SpaceModel (D n):=(V n).sameChartedSpace (d n)
  letI(n:ℕ):IsManifold CutModel ∞ (D n):=(V n).sameDoubleIsManifold (d n)
  let A:∀n,ActualSpatialMetricAtlas (D n):=fun n=>(st n).A'
  let F:∀n,C30RTod5ActualSameFillingSharpFamily (A n):=fun n=>(st n).F
  let P:∀n,OpenPartialHomeomorph Q₀ (D n):=fun n=>(st n).P
  ∀(ref:∀n,D n)(u:∀n,D n→ᵇℝ)(sol:∀n,C30RTod5ActualNormalizedSharpZero (F n) (ref n) (s n) (u n)),
  (∀E:Set Q₀,IsCompact E→∃w:ℝ,∀ᶠn in atTop,∀p∈E,p∈(P n).source ∧ |u n (P n p)|≤w)→
  ∀(ac:∀n (p:D n),ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ ((A n).chart p).symm ((A n).chart p).target),
  let uc:∀n (p:D n),ContDiffOn ℝ 2 (u n∘((A n).chart p).symm) ((A n).chart p).target:=
    fun n p=>(contMDiffOn_iff_contDiffOn.mp ((sol n).1.comp_contMDiffOn (ac n p))).of_le (by simp)
  let reg:=fun n=>((F n).nativeSharp (s n)).registerSameHeight 0 (u n) (uc n) (sol n).2.2.1
  let Nb:=fun (n:ℕ)(p:Q₀)=>(c30rTod2OriginalStationaryComparisonL N Qe (s n) ((P n).symm (P n p)))^(1/3:ℝ)/
        Real.sqrt (actualFillingCenteredNativePressure (A n) ((F n).nativeSharp (s n)) 0 (P n p) (u n∘((A n).chart (P n p)).symm))
  ∀η>0,∃r>0,∃m≥0,∀ρ∈Ioo (0:ℝ) r,∀ᶠn in atTop,∀p∈(book.log (some i)).source,
    (book.log (some i) p).1= -Real.log ρ→|Nb n p|≤η ∧
    |(reg n).writtenFixedComparisonAngle (fun _=>0) (P n p) ((A n).chart (P n p) (P n p))|≤m

/-- Use the original selected ordinary or mixed positive end, not a substitute
angular model. The original finite sets of receiving charts pay the meridian,
the material observer and the strictly positive temporal pressure of the same
filled root. -/
theorem c30rTod6_the_original_selected_positive_end_on_the_actual_vanishing_stages_pays_all_its_native_lapses_and_angles_from_one_fixed_compact_oscillation
 (adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
 (F₀:ℝ→edgeOf R₀.sectionSet→edgeOf R₀.sectionSet)(i:(edgeComponents R₀.sectionSet))[Nonempty ((c30rTod6PositiveMeasuredStageMarkedCarrier R₀) i)]
 (D₀:PhysicalReferenceForOneOriginalMark R₀ i)(eOld:OpenPartialHomeomorph Q₀ (ℝ×(c30rTod6PositiveMeasuredStageMarkedCarrier R₀) i))
 {oldClock:ActualGraphNativeLogClockCollars Q₀ (Option (edgeComponents R₀.sectionSet))}(U:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=(c30rTod6PositiveMeasuredStageMarkedCarrier R₀) i) oldClock (some i))
 (j₀:ℝ→(c30rTod6PositiveMeasuredStageMarkedCarrier R₀) i→M)(l:ℝ)(κ:(edgeComponents R₀.sectionSet)→ℝ)(kp:0<κ i)(cut:U.cut≤l)
 (C:ActualGraphNativeLogClockCollars Q₀ (Option (edgeComponents R₀.sectionSet)))(book:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q₀) (c30rTod6PositiveMeasuredStageMarkedCarrier R₀))
 (same:book.log (some i)=U.chart)(sameCh:U.charted=book.ch (some i))
 (zero:∀s>l,∀y,(N.product (0,U.chart.symm (s,y))).val=j₀ s y)
 (strong:OriginalAllFourPhysicalCanonicalRimsKeepTheirExactOrdinaryPacketAngularStructureAndTheActualAllTimeMarkedMixedTransport adm Qe R₀ F₀ i D₀ eOld U.charted U.time.t j₀)
 (sep:Pairwise (fun j k=>Disjoint (book.log j).source (book.log k).source))
 (raw:∀x∈H.outside,c30rOriginalF H x<1)
 (G:letI:∀j:(Option (edgeComponents R₀.sectionSet)),ChartedSpace ((C30RTod5SharpRimVectorModel (I:=edgeComponents R₀.sectionSet)) j) ((C30RTod5SharpRimAngle (c30rTod6PositiveMeasuredStageMarkedCarrier R₀)) j):=book.ch;C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=(C30RTod5SharpRimVectorModel (I:=edgeComponents R₀.sectionSet))) (C30RTod5SharpRimAngle (c30rTod6PositiveMeasuredStageMarkedCarrier R₀)))
 (tr:∀j:(Option (edgeComponents R₀.sectionSet)),(C30RTod5SharpRimAngle (c30rTod6PositiveMeasuredStageMarkedCarrier R₀)) j→ℝ×ℝ×ℝ)
 (clock:∃r>0,∃α>0,∀ρ:(edgeComponents R₀.sectionSet)→ℝ,(∀j,ρ j∈Ioo (0:ℝ) r)→
     let marks:=⋃j:(edgeComponents R₀.sectionSet),Set.range (fun y:(c30rTod6PositiveMeasuredStageMarkedCarrier R₀) j=>(book.log (some j)).symm (-Real.log (ρ j),y))
     IsCompact marks ∧ ∀q∈marks,∀p:Q₀,q∈(extChartAt CutModel p).source→∀s∈Icc (0:ℝ) 1,
       α≤graphActualClockSquare (c30rGSharpFromOriginal N Qe p s) (axisRead 0) (c30rTod5OriginalLiftAt H p q 0))
 (positive:letI(j:(edgeComponents R₀.sectionSet)):ChartedSpace Ω ((c30rTod6PositiveMeasuredStageMarkedCarrier R₀) j):=book.ch (some j);
      C30RTod6TheActualSharpPositiveEndHasItsUniformTwoPageHeightFromOnlyOneTrueRimTrace N Qe book i (κ i) C 1
        (max l (book.base (some i))) G tr):
 letI:∀j:(Option (edgeComponents R₀.sectionSet)),ChartedSpace ((C30RTod5SharpRimVectorModel (I:=edgeComponents R₀.sectionSet)) j) ((C30RTod5SharpRimAngle (c30rTod6PositiveMeasuredStageMarkedCarrier R₀)) j):=book.ch
 letI(k:(edgeComponents R₀.sectionSet)):ChartedSpace Ω ((C30RTod5SharpRimAngle (c30rTod6PositiveMeasuredStageMarkedCarrier R₀)) (some k)):=book.ch (some k)
 letI(k:(edgeComponents R₀.sectionSet)):ChartedSpace Ω ((c30rTod6PositiveMeasuredStageMarkedCarrier R₀) k):=book.ch (some k)
 ∀(man:IsManifold I₂ ∞ ((c30rTod6PositiveMeasuredStageMarkedCarrier R₀) i))(X₀:C30RTod5FixedNativePhysicalTerminalCapAngles ((c30rTod6PositiveMeasuredStageMarkedCarrier R₀) i))
   (phase:C30RTod5ActualCommonCapAngularPhase X₀),
   OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,um} adm N Qe R₀ F₀ i D₀ eOld U.chart j₀ U.time.t l (book.ch (some i)) (κ i) X₀ phase (book.angle (some i)) →
   C30RTod5ActualMatchedInnerCapPaysOldAndActivePhysicalTests (Y:=(c30rTod6PositiveMeasuredStageMarkedCarrier R₀)) N Qe i (book.log (some i)) l (κ i) X₀ phase (book.angle (some i)) →
   C30RTod6TheGenuinePositiveStageMemberPaysItsTwoOriginalMeasurementsFromOnlyTheRetainedCompactOscillation R₀ N Qe C book G tr κ i:=by
  classical
  have finiteRoster:rosterFinite=c30rTod6OriginalDefaultFiniteMeasureRoster (I:=(edgeComponents R₀.sectionSet)):=Subsingleton.elim _ _
  subst rosterFinite
  letI:∀j:(Option (edgeComponents R₀.sectionSet)),ChartedSpace ((C30RTod5SharpRimVectorModel (I:=edgeComponents R₀.sectionSet)) j) ((C30RTod5SharpRimAngle (c30rTod6PositiveMeasuredStageMarkedCarrier R₀)) j):=book.ch
  letI(k:(edgeComponents R₀.sectionSet)):ChartedSpace Ω ((C30RTod5SharpRimAngle (c30rTod6PositiveMeasuredStageMarkedCarrier R₀)) (some k)):=book.ch (some k)
  letI(k:(edgeComponents R₀.sectionSet)):ChartedSpace Ω ((c30rTod6PositiveMeasuredStageMarkedCarrier R₀) k):=book.ch (some k)
  intro manifold X₀ phase chosen cap
  letI:IsManifold I₂ ∞ ((c30rTod6PositiveMeasuredStageMarkedCarrier R₀) i):=manifold
  letI:IsManifold I₂ ∞ ((C30RTod5SharpRimAngle (c30rTod6PositiveMeasuredStageMarkedCarrier R₀)) (some i)):=manifold
  letI:CompactSpace ((C30RTod5SharpRimAngle (c30rTod6PositiveMeasuredStageMarkedCarrier R₀)) (some i)):=inferInstanceAs (CompactSpace ((c30rTod6PositiveMeasuredStageMarkedCarrier R₀) i))
  letI:Nonempty ((C30RTod5SharpRimAngle (c30rTod6PositiveMeasuredStageMarkedCarrier R₀)) (some i)):=inferInstanceAs (Nonempty ((c30rTod6PositiveMeasuredStageMarkedCarrier R₀) i))
  have gap(q:Q₀):c30rOriginalF H (N.product (0,q)).val<1:=raw _ (N.product _).property
  have physical:=c30rTod6_every_registered_positive_gravity_cap_in_the_same_sharp_filling_has_its_own_fixed_sphere_lapse_book_on_the_actual_native_rotation_clock_before_solving_any_of_its_compact_equations
    R₀ adm N Qe qa qb qψ F₀ i D₀ eOld U j₀ l (κ i) kp cut book same sameCh zero strong gap X₀ phase chosen
  have observer:=c30rTod6_every_registered_positive_gravity_end_of_the_actual_physical_cap_roster_gives_its_own_native_regular_page_and_genuine_material_time_observer_on_the_original_filling_root
    R₀ (Sigma (C30RTod5SharpRimAngle (c30rTod6PositiveMeasuredStageMarkedCarrier R₀))) adm N Qe qa qb qψ F₀ i D₀ eOld U j₀ l (κ i) kp cut book same sameCh zero strong sep gap X₀ phase chosen cap
  obtain ⟨Z,ti,mark,θ,Xw,near,σ,μ,ν,_,sign,_,_,_,elig,_,reader⟩:=observer
  letI:TopologicalSpace Z:=ti
  letI:CompactSpace Z:=⟨by simpa only [mark.surjective.range_eq] using isCompact_range mark.continuous⟩
  have affine:∃r>0,∀ρ∈Ioo (0:ℝ) r,∀p∈(book.log (some i)).source,(book.log (some i) p).1= -Real.log ρ→∀v∈Icc (0:ℝ) 1,
      0<graphActualClockSquare (c30rGSharpFromOriginal N Qe p v) (axisRead 0) (c30rTod5OriginalLiftAt H p p 0):=by
    obtain ⟨r,rp,α,ap,all⟩:=clock
    refine ⟨r,rp,?_⟩
    intro ρ ρp p ps level v vs
    have atRadius:=all (fun _=>ρ) (fun _=>ρp)
    have pin:p∈⋃k:(edgeComponents R₀.sectionSet),Set.range (fun y:(c30rTod6PositiveMeasuredStageMarkedCarrier R₀) k=>(book.log (some k)).symm (-Real.log ρ,y)):=by
      apply Set.mem_iUnion.mpr
      refine ⟨i,(book.log (some i) p).2,?_⟩
      have pair:(-Real.log ρ,(book.log (some i) p).2)=book.log (some i) p:=Prod.ext level.symm rfl
      change (book.log (some i)).symm (-Real.log ρ,(book.log (some i) p).2)=p
      rw [pair,(book.log (some i)).left_inv ps]
    exact ap.trans_le (atRadius.2 p pin p (mem_extChartAt_source p) v vs)
  obtain ⟨bd,big,ed,rimC,height⟩:=c30rTod6_the_same_positive_end_receives_one_two_page_height_bound_for_all_of_its_shrinking_band_roots_from_the_true_compact_sphere_values_and_the_actual_installed_caps
    N Qe book i (κ i) kp C 1 (max l (book.base (some i))) G tr positive
  unfold C30RTod6TheGenuinePositiveStageMemberPaysItsTwoOriginalMeasurementsFromOnlyTheRetainedCompactOscillation
  intro G' L old term δ s dp sp b c h origin dur st grows K d D V
  letI(n:ℕ):ChartedSpace SpaceModel (D n):=(V n).sameChartedSpace (d n)
  letI(n:ℕ):IsManifold CutModel ∞ (D n):=(V n).sameDoubleIsManifold (d n)
  intro A F P ref u sol compactH ac uc reg Nb η ηp
  letI:T2Space Q₀:=H.actualOutsideOrbitT2
  letI:SecondCountableTopology Q₀:=H.actualOutsideOrbitSecondCountable
  letI(n:ℕ):CompactSpace (K n):=isCompact_iff_compactSpace.mp (st n).X.compactCut
  letI(n:ℕ):ConnectedSpace (K n):=isConnected_iff_connectedSpace.mp (st n).X.connectedCut
  letI(n:ℕ):CompactSpace (D n):=actualFillingDouble_compact (d n) (st n).A.dcont
  letI(n:ℕ):ConnectedSpace (D n):=actualFillingDouble_connected (d n) (st n).A.dcont (st n).X.nonemptyRim
  letI(n:ℕ):T2Space (D n):=inferInstanceAs (T2Space (ActualFillingDouble (d n)))
  letI(n:ℕ):SecondCountableTopology (D n):=inferInstanceAs (SecondCountableTopology (ActualFillingDouble (d n)))
  letI(n:ℕ):MeasurableSpace (D n):=borel (D n)
  letI(n:ℕ):BorelSpace (D n):=⟨rfl⟩
  letI(n:ℕ):Nonempty (D n):=⟨ref n⟩
  letI(n:ℕ):IsFiniteMeasure (A n).volume:=by
    letI:PseudoMetricSpace (D n):=TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
    exact (c30rTod5_the_same_selected_double_chart_book_supplies_both_native_smooth_directions_and_its_own_actual_finite_volume
      (V n) inferInstance inferInstance inferInstance inferInstance (ref n) (A n) (st n).j (st n).frameTag).2.2
  let j:(Option (edgeComponents R₀.sectionSet)):=some i
  have rates(n:ℕ): (st n).cap.kind j=.nondegenerate ∧ (st n).cap.timeUnits j=1 ∧ (st n).cap.κ j=κ i ∧
      (st n).cap.scale j=4*Real.exp (-c n j) ∧
      (st n).R.lo j=(st n).cap.gapUnits j*(4*Real.exp (-c n j))/4 ∧
      (st n).R.hi j=3*(st n).cap.gapUnits j*(4*Real.exp (-c n j))/4:=by
    let S:=st n
    have hkind:S.cap.kind j=.nondegenerate:=(S.capRates j).1.trans (if_neg kp.ne')
    have htime:S.cap.timeUnits j=1:=(S.capRates j).2.2.2.2
    have hκ:S.cap.κ j=κ i:=(S.capRates j).2.1
    have hscale:S.cap.scale j=4*Real.exp (-c n j):=(S.capRates j).2.2.1
    refine ⟨hkind,htime,hκ,hscale,?_,?_⟩
    · rw [(S.scales j).1,←(S.capRates j).2.2.2.1]
      simp only [show c30rTod5IsOriginalAFLabel j=false from rfl,Bool.false_eq_true,if_false]
      change S.cap.gapUnits j*((4*Real.exp (-c n j))/4)=S.cap.gapUnits j*(4*Real.exp (-c n j))/4
      ring
    · rw [(S.scales j).2.1,←(S.capRates j).2.2.2.1]
      simp only [show c30rTod5IsOriginalAFLabel j=false from rfl,Bool.false_eq_true,if_false]
      change S.cap.gapUnits j*(3*(4*Real.exp (-c n j))/4)=3*S.cap.gapUnits j*(4*Real.exp (-c n j))/4
      ring
  have outside(n:ℕ)(t:ℝ)(ts:t∈Icc (δ n) 1):∃x,(F n).G t x ((A n).chart x x) 0 0<0:=by
    obtain ⟨x,here⟩:=(st n).outer
    exact ⟨x,(here ⟨t,ts⟩).2.2⟩
  have inc(n:ℕ)(q:Q₀)(qp:q∈(P n).source):∃hit:q∈K n,P n q=actualFillingDoubleIncl (d n) true ⟨q,hit⟩:=
    ⟨(st n).ret qp,((st n).incl q qp).1⟩
  have whole:=height c b (fun n=>(st n).plog) (fun n=>(st n).φ) (fun n=>(st n).X) L (fun n=>(st n).A) (fun n=>(st n).R)
    δ s dp sp (fun n=>(st n).cap) (fun n=>(st n).W) grows (fun n=>(st n).Cstart j)
    (fun n=>(st n).sourceRead) (fun n=>(st n).entryRead) (fun n=>(st n).W.native)
    (fun n=>(st n).sides j) (fun n=>(st n).label) (fun n t=>(st n).gapRead j t)
    (fun n=>((st n).radial j).2.2.2.2.1) (fun n t=>((st n).radial j).2.2.2.2.2 t)
    (fun n=>(st n).installed) rates (fun n y t v _ _=>let q:=(st n).capFields ⟨j,y⟩ (t,v);⟨q.1,q.2.1,q.2.2.1⟩)
    old term A F (fun n=>(st n).j) (fun n=>(st n).frameTag) (fun n=>(st n).readAll)
    (fun n=>(st n).lor) outside P inc ref u sol (compactH _ rimC)
  obtain ⟨B₀,_,paid⟩:=whole
  let E:=fun n=>{x:D n|x.val.2.val∈(book.log j).source ∧ bd≤(book.log j x.val.2.val).1}
  obtain ⟨B,Bp,allHeight⟩:=extendHeightOverTheFiniteActualHead6 u E B₀ (paid.mono (fun n hh x hx=>hh x hx.1 hx.2))
  let φ:=fun n=>(st n).φ
  have all:=c30rTod6_each_original_positive_marked_sphere_pays_both_its_base_lapse_and_its_affine_native_angle_together_on_the_one_shrinking_sequence_without_an_angularly_dependent_late_index
    (Y:=(C30RTod5SharpRimAngle (c30rTod6PositiveMeasuredStageMarkedCarrier R₀))) (J:=Sigma (C30RTod5SharpRimAngle (c30rTod6PositiveMeasuredStageMarkedCarrier R₀))) N Qe book.log book.base book.target sep j l (κ i) kp X₀ phase cap.1 D₀.P physical
    mark θ Xw near elig (c30rTod6NativeFiniteClockPhase phase.action phase.ang σ) μ ν σ sign raw (book.invSmooth j) affine bd B η Bp ηp
    b c c30rTod5IsOriginalAFLabel φ grows (fun n=>(st n).Cstart) (fun n k=>((st n).radial k).2.1)
    (fun n k=>((st n).radial k).2.2.2.1) (reader B bd Bp (fun n=>b n j) grows)
  obtain ⟨r,rp,m,mp,measured⟩:=all
  refine ⟨r,rp,m,mp,?_⟩
  have center(n:ℕ)(p:Q₀)(hp:p∈(P n).source): (A n).chart (P n p) (P n p)=extChartAt CutModel p p ∧
      ((F n).nativeSharp (s n)).metricAt 0 (P n p) (actualAxisRepack.symm (0,extChartAt CutModel p p))=
      c30rGSharpFromOriginal N Qe p (s n) (actualAxisRepack.symm (0,extChartAt CutModel p p)):=by
    have atP:=(st n).reg p hp p hp (mem_extChartAt_source p)
    exact ⟨atP.2.1,atP.2.2 (s n) (sp n) 0⟩
  exact measured (fun n=>(st n).X) (fun _=>L) (fun n=>(st n).A) (fun n=>(st n).R) δ dp
    (fun n=>(st n).W) (fun _=>old) (fun _=>term) (fun n=>⟨origin n,(st n).reference⟩)
    (fun n=>(st n).sides) (fun n k=>((st n).scales k).2.1) A F (fun n=>(st n).j)
    (fun n=>(st n).frameTag) (fun n q hq=>(st n).coreTag q true hq) (fun n=>(st n).readAll)
    ac s ref u sp sol (fun n=>(st n).lor (s n) (sp n)) (fun n=>allHeight n) P (fun n=>(st n).source) inc center
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_original_selected_positive_end_on_the_actual_vanishing_stages_pays_all_its_native_lapses_and_angles_from_one_fixed_compact_oscillation
