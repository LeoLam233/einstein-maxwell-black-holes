import C30RTod6EveryOriginalSignedPositiveEndSectorOfTheExistingUncutSectionProducesItsOwnRegularOddGraphInTheActualUnscaledSpacetimeChartWithItsGenuineLogRadiusR2
import C30RTod6TheOneActualGlobalRetainedPageOfEachShrinkingBandFillingCarriesTheSameSmoothFiniteEndRoofAsItsLocalPhysicalClockAndAllItsTrueAngularAndNativePressureData
import C30RTod6TheSameChosenOrdinaryOrEitherMixedPositiveCapSuppliesOneTrueUnscaledSignedLorentzAndRotatingClockRoomAtEveryOriginalAngularMarkForItsOwnFinalSectionR2
import C30RTod6TheSameActualOrdinaryAndMixedMembersOfThePhysicalPhaseStagesPayEveryNativePositiveSphereOnTheirRealShrinkingBandsFromOneCompactHeight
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
local instance c30rTod6FinalSignedStageOrbitChartMJ : ChartedSpace SpaceModel Q₀:=H.actualOrbitChartedSpace
local instance c30rTod6FinalSignedStageOrbitManifoldMJ : IsManifold CutModel ∞ Q₀:=H.actualOrbitIsManifold
private theorem boundTheActualFiniteHeadOfTheSignedFinalStageMJ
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
private abbrev c30rTod6ActualSignedStageCarrierMJ (R:OriginalC30RSignedDegreeSection H)(j:edgeComponents R.sectionSet):=↥j.val
local notation "Y₀" => c30rTod6ActualSignedStageCarrierMJ R₀
local notation "Idx" => Option I₀
local notation "Ang" => C30RTod5SharpRimAngle Y₀
local notation "Nov" => C30RTod5SharpRimVectorModel (I:=I₀)
private abbrev c30rTod6ActualEnumOfSignedStageMJ {I:Type*}[Fintype I]:Fintype (Option I):=inferInstance
variable [Fintype (edgeComponents R₀.sectionSet)][rosterFinite:Fintype (Option (edgeComponents R₀.sectionSet))][∀i:(edgeComponents R₀.sectionSet),CompactSpace ((c30rTod6ActualSignedStageCarrierMJ R₀) i)]

/-- Boundedness at the original deep cut comes from the single retained compact oscillation.  The roof and the global filling injection in its law are never substituted by an independently chosen local graph. -/
theorem c30rTod6_the_actual_positive_roots_give_their_signed_final_limit_on_the_preassigned_chart_and_the_same_cap_time_hand_without_an_angular_reselection
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (i:(edgeComponents R₀.sectionSet))[Nonempty ((c30rTod6ActualSignedStageCarrierMJ R₀) i)]
 (D₀:PhysicalReferenceForOneOriginalMark R₀ i)
 (l:ℝ)(κ:(edgeComponents R₀.sectionSet)→ℝ)(kp:0<κ i)
 (C:ActualGraphNativeLogClockCollars Q₀ (Option (edgeComponents R₀.sectionSet)))(book:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q₀) (c30rTod6ActualSignedStageCarrierMJ R₀))
 (target:∀t>l,∀y,(t,y)∈(book.log (some i)).target)
 (sep:Pairwise (fun j k=>Disjoint (book.log j).source (book.log k).source))
 (raw:∀x∈H.outside,c30rOriginalF H x<1)
 (G:letI:∀j:(Option (edgeComponents R₀.sectionSet)),ChartedSpace ((C30RTod5SharpRimVectorModel (I:=edgeComponents R₀.sectionSet)) j) ((C30RTod5SharpRimAngle (c30rTod6ActualSignedStageCarrierMJ R₀)) j):=book.ch;C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=(C30RTod5SharpRimVectorModel (I:=edgeComponents R₀.sectionSet))) (C30RTod5SharpRimAngle (c30rTod6ActualSignedStageCarrierMJ R₀)))
 (tr:∀j:(Option (edgeComponents R₀.sectionSet)),(C30RTod5SharpRimAngle (c30rTod6ActualSignedStageCarrierMJ R₀)) j→ℝ×ℝ×ℝ)
 (positive:letI(j:(edgeComponents R₀.sectionSet)):ChartedSpace Ω ((c30rTod6ActualSignedStageCarrierMJ R₀) j):=book.ch (some j);
      C30RTod6TheActualSharpPositiveEndHasItsUniformTwoPageHeightFromOnlyOneTrueRimTrace N Qe book i (κ i) C 1
        (max l (book.base (some i))) G tr):
 letI:∀j:(Option (edgeComponents R₀.sectionSet)),ChartedSpace ((C30RTod5SharpRimVectorModel (I:=edgeComponents R₀.sectionSet)) j) ((C30RTod5SharpRimAngle (c30rTod6ActualSignedStageCarrierMJ R₀)) j):=book.ch
 letI(k:(edgeComponents R₀.sectionSet)):ChartedSpace Ω ((C30RTod5SharpRimAngle (c30rTod6ActualSignedStageCarrierMJ R₀)) (some k)):=book.ch (some k)
 letI(k:(edgeComponents R₀.sectionSet)):ChartedSpace Ω ((c30rTod6ActualSignedStageCarrierMJ R₀) k):=book.ch (some k)
 ∀(man:IsManifold I₂ ∞ ((c30rTod6ActualSignedStageCarrierMJ R₀) i))(X₀:C30RTod5FixedNativePhysicalTerminalCapAngles ((c30rTod6ActualSignedStageCarrierMJ R₀) i))
   (phase:C30RTod5ActualCommonCapAngularPhase X₀),
   C30RTod5ActualOldInnerPhysicalTravel N (book.log (some i)) l (κ i) X₀ phase →
 let G':=c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook G (fun j:(Option (edgeComponents R₀.sectionSet))=>j.isSome) tr
 ∀(L:(ℝ×Ω)≃L[ℝ]SpaceModel)(old:Bool×Q₀)(term:Sigma (C30RTod5SharpRimAngle (c30rTod6ActualSignedStageCarrierMJ R₀)))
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
  Tendsto s atTop (𝓝 0) → ∀ψ:Q₀→ℝ, Continuous ψ →
  (∀p:Q₀,Tendsto (fun n=>u n (P n p)) atTop (𝓝 (ψ p))) →
  (∃b₀ B:ℝ, 0≤B ∧ ∀p∈(book.log (some i)).source,b₀≤(book.log (some i) p).1→|ψ p|≤B) ∧
   ∀(a:Ang (some i))(k:OpenPartialHomeomorph (Ang (some i)) Ω)(X:SpaceTimeModel→M)(g:ℝ→Cov2)(g₁:Cov2)(Omega:Opens SpaceTimeModel)(σ μ ν:ℝ),
    σ=phase.ang → σ^2=1 → 0<μ → 0<ν → μ*ν=1 →
    c30rTod6NativeFiniteClockPhase phase.action phase.ang σ=D₀.P →
    a∈k.source → ContMDiffOn I₂ I₂ ∞ k.symm k.target →
    C30RTod6SamePhysicalPositiveSectorForAnOriginalUncutEnd Qe N (book.log (some i)) k D₀.P X g g₁ Omega (κ i) μ ν σ l (k a) →
    C30RTod6TheTrueUnscaledPositiveSignedRoomReadsItsOwnUncutSection Qe N (book.log (some i)) k D₀.P X g (κ i) μ ν σ (k a) ψ:=by
  classical
  have finiteRoster:rosterFinite=c30rTod6ActualEnumOfSignedStageMJ (I:=(edgeComponents R₀.sectionSet)):=Subsingleton.elim _ _
  subst rosterFinite
  letI:∀j:(Option (edgeComponents R₀.sectionSet)),ChartedSpace ((C30RTod5SharpRimVectorModel (I:=edgeComponents R₀.sectionSet)) j) ((C30RTod5SharpRimAngle (c30rTod6ActualSignedStageCarrierMJ R₀)) j):=book.ch
  letI(k:(edgeComponents R₀.sectionSet)):ChartedSpace Ω ((C30RTod5SharpRimAngle (c30rTod6ActualSignedStageCarrierMJ R₀)) (some k)):=book.ch (some k)
  letI(k:(edgeComponents R₀.sectionSet)):ChartedSpace Ω ((c30rTod6ActualSignedStageCarrierMJ R₀) k):=book.ch (some k)
  intro manifold X₀ phase travel
  letI:IsManifold I₂ ∞ ((c30rTod6ActualSignedStageCarrierMJ R₀) i):=manifold
  letI:IsManifold I₂ ∞ ((C30RTod5SharpRimAngle (c30rTod6ActualSignedStageCarrierMJ R₀)) (some i)):=manifold
  letI:CompactSpace ((C30RTod5SharpRimAngle (c30rTod6ActualSignedStageCarrierMJ R₀)) (some i)):=inferInstanceAs (CompactSpace ((c30rTod6ActualSignedStageCarrierMJ R₀) i))
  letI:Nonempty ((C30RTod5SharpRimAngle (c30rTod6ActualSignedStageCarrierMJ R₀)) (some i)):=inferInstanceAs (Nonempty ((c30rTod6ActualSignedStageCarrierMJ R₀) i))
  have gap(q:Q₀):c30rOriginalF H (N.product (0,q)).val<1:=raw _ (N.product _).property
  obtain ⟨bd,big,ed,rimC,height⟩:=c30rTod6_the_same_positive_end_receives_one_two_page_height_bound_for_all_of_its_shrinking_band_roots_from_the_true_compact_sphere_values_and_the_actual_installed_caps
    N Qe book i (κ i) kp C 1 (max l (book.base (some i))) G tr positive
  intro G' L old term δ s dp sp b c h origin dur st grows K d D V
  letI(n:ℕ):ChartedSpace SpaceModel (D n):=(V n).sameChartedSpace (d n)
  letI(n:ℕ):IsManifold CutModel ∞ (D n):=(V n).sameDoubleIsManifold (d n)
  intro A F P ref u sol compactH vanish ψ continuousψ converges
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
  obtain ⟨B,Bp,allHeight⟩:=boundTheActualFiniteHeadOfTheSignedFinalStageMJ u E B₀ (paid.mono (fun n hh x hx=>hh x hx.1 hx.2))
  constructor
  · refine ⟨bd,B,Bp,?_⟩
    intro p ps deep
    obtain ⟨m,active⟩:=compactH {p} isCompact_singleton
    refine le_of_tendsto ((converges p).abs) ?_
    filter_upwards [active] with n good
    obtain ⟨hit,back⟩:=inc n p ((good p (mem_singleton p)).1)
    apply allHeight n
    rw [back]
    exact ⟨ps,deep⟩
  · obtain ⟨lo,floor,actualRoof⟩:=c30rTod6_the_wholly_retained_original_page_of_every_actual_late_root_has_the_same_positive_meridian_roof_as_its_physical_end_clock_without_changing_its_global_pointwise_limit
      (Y:=Ang) (J:=Sigma Ang) N Qe book.log book.base book.target sep j l (κ i) kp X₀ phase travel gap (book.invSmooth j) bd
    intro a k X g g₁ Omega σ μ ν eqSpeed ss up vp recip phaseRead ks ki geom
    rw [←phaseRead] at geom ⊢
    obtain ⟨⟨angular,sector⟩,observer,clock⟩:=geom
    obtain ⟨ε,ep,useε⟩:=c30rTod6_the_true_positive_gravity_sector_of_the_registered_original_compact_roots_produces_the_actual_signed_chart_of_the_same_final_section_and_keeps_its_real_unscaled_hyperbolic_radius
      Qe N (book.log j) k (c30rTod6NativeFiniteClockPhase phase.action phase.ang σ) X g g₁ Omega (κ i) μ ν B σ lo kp up vp Bp ss (k a) angular sector (observer B Bp) (clock lo floor) (fun t ht m=>target t (floor.trans_lt ht) m)
    have ep':ε∈Ioc (0:ℝ) ε:=⟨ep,le_rfl⟩
    have actual:=actualRoof k ki σ B ε (k a) ss ep b c c30rTod5IsOriginalAFLabel (fun n=>(st n).φ)
      grows (fun n=>(st n).Cstart) (fun n t=>((st n).radial t).2.1) (fun n t=>((st n).radial t).2.2.2.1)
      (fun n=>(st n).X) (fun _=>L) (fun n=>(st n).A) (fun n=>(st n).R) δ dp (fun n=>(st n).W)
      (fun _=>old) (fun _=>term) (fun n=>⟨origin n,(st n).reference⟩) (fun n=>(st n).sides) (fun n t=>((st n).scales t).2.1)
      A F (fun n=>(st n).j) (fun n=>(st n).frameTag) (fun n p hp=>(st n).coreTag p true hp) (fun n=>(st n).readAll)
      s sp ref u sol (fun n=>(st n).lor (s n) (sp n)) (fun n=>allHeight n) P (fun n=>(st n).source) inc
    dsimp only at actual
    obtain ⟨smooth,lor,fields,roofs⟩:=actual
    exact useε ε ep' A (fun n=>(F n).nativeSharp (s n)) P 0 s (fun _=>0) (fun n=>b n j)
      (fun n=>⟨(dp n).trans (sp n).1,(sp n).2⟩) le_rfl grows u smooth (fun n=>(sol n).2.2.1) (fun n=>(sol n).2.2.2) lor
      (fun n p x pp xp ext=>let z:=(st n).reg p pp x xp ext; ⟨z.1,z.2.1,z.2.2 (s n) (sp n)⟩)
      fields (fun n=>⟨_,roofs n⟩) ψ continuousψ vanish converges
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_actual_positive_roots_give_their_signed_final_limit_on_the_preassigned_chart_and_the_same_cap_time_hand_without_an_angular_reselection
