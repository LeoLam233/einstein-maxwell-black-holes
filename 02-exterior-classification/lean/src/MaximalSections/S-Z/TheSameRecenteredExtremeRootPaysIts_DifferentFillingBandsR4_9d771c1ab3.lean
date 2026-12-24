import C30RTod5TheSameTwoPhysicalExtremeShouldersAndBothStrictlyRetainedPagesSupplyTheWholeSolvedHeightOnOneOriginalFixedRimR2
import C30RTod5TheActualTwoWaySharpFillingPathsPayTheSameNormalizedGraphHeightWithoutOldTemporalityR3
import C30RTod5TheSameActuallyNormalizedSharpZerosPayAllCofinalADMInputsWithoutChangingPhysicalShift

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix MeasureTheory ContinuousLinearMap
open Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryTransform Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryRicci
open C30RSeatEnds
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
variable {M S I:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)} {τ:ℝ} [Fintype I]
variable {Y:I→Type*}[∀i,TopologicalSpace (Y i)] {T:Type*}
variable {J:I→Type*}
local notation "Q" => C30RBase H
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel

section FixedPhysicalClock
variable {K₁ D₁:Type*}[TopologicalSpace D₁]
variable [T2Space D₁][ChartedSpace SpaceModel D₁][IsManifold CutModel ∞ D₁][PreconnectedSpace D₁]
variable (incl:Bool→K₁→D₁)

set_option maxHeartbeats 0 in
/-- The same two true causal events control the height on both sheets of
the same compact, after normalization at a prescribed point of its
original positive page. Only that actual root's canonical evenness
is used; no second negative-page normalization is chosen. -/
theorem c30rTod5_the_same_two_fixed_original_causal_events_give_the_common_height_on_both_copies_after_normalizing_at_its_one_true_original_point
    (A:ActualSpatialMetricAtlas D₁)(F:C30RTod5ActualSameFillingSharpFamily A)(s:ℝ)
    (dir:C30RTod5PhysicalFutureAffineColumn A F s) (u:D₁→ᵇℝ)(site fixed:K₁)(S₀:Set K₁)
    (siteS:site∈S₀)(T₀:ℝ)(root:C30RTod5ActualNormalizedSharpZero F (incl true site) s u)
    (he:∀p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (lor:∀p y,y∈(A.chart p).target→∃L:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀a b,actualFillingPair4 (F.G s p y) a b=graphMinkowskiPair (L a) (L b))
    (initial:∃p:D₁,let y:=A.chart p p;let G:=(F.nativeSharp s).metricAt 0 p;let z:=actualFillingNativeADMRead p y
      let W:=actualAxisRepack.symm ((1:ℝ),dir.v p y)
      chartB G z (eAxis 0) (eAxis 0)<0 ∧ chartB G z W (eAxis 0)<0)
    (even:∀q:K₁,u (incl false q)=u (incl true q))
    (travel:∀q∈S₀,C30RTod5TrueSharpFilledTimelikeChain A F s dir
        (-T₀,incl true fixed) (0,incl true q) ∧
      C30RTod5TrueSharpFilledTimelikeChain A F s dir
        (0,incl true q) (T₀,incl true fixed)):
    ∀b q,q∈S₀→|u (incl b q)|≤2*T₀:=by
  let anchor:=incl true site
  let ref:=incl true fixed
  obtain ⟨zero,smooth,paid⟩:=F.the_same_normalized_sharp_zero_pays_every_native_room_input anchor s u he root
  have uc(p:D₁):ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target:=(smooth p).of_le (by simp)
  have orient:=c30rTod5_one_actual_future_physical_column_orients_every_true_sharp_path_from_the_same_positive_graph
    A F s dir u uc (paid 0).1 lor initial
  let h:=fun z:ℝ×D₁=>z.1-u z.2
  have mono {a b:ℝ×D₁}(p:C30RTod5TrueSharpFilledTimelikeChain A F s dir a b):h a≤h b:=by
    induction p with
    | refl=>rfl
    | tail _ piece ih=>
      obtain ⟨p⟩:=piece
      exact ih.trans (c30rTod5_the_actual_sharp_graph_clock_is_monotone_on_one_true_filled_timed_piece
        A F s dir u u.continuous uc orient p)
  have plus(q:K₁)(hq:q∈S₀):|u (incl true q)-u ref|≤T₀:=by
    obtain ⟨l,r⟩:=travel q hq
    have l₀:=mono l
    have r₀:=mono r
    change -T₀-u ref≤0-u (incl true q) at l₀
    change 0-u (incl true q)≤T₀-u ref at r₀
    exact abs_le.mpr ⟨by linarith only [l₀,r₀],by linarith only [l₀,r₀]⟩
  have refPrice:|u ref|≤T₀:=by
    have p:=plus site siteS
    change u anchor=0 at zero
    change |u anchor-u ref|≤T₀ at p
    rw [zero,zero_sub,abs_neg] at p
    exact p
  intro b q mem
  have centered:|u (incl b q)-u ref|≤T₀:=by
    cases b with
    | true=>exact plus q mem
    | false=>rw [even q];exact plus q mem
  calc
    |u (incl b q)|=|(u (incl b q)-u ref)+u ref|:=by congr 1; ring
    _≤|u (incl b q)-u ref|+|u ref|:=abs_add_le _ _
    _≤T₀+T₀:=add_le_add centered refPrice
    _=2*T₀:=by ring
end FixedPhysicalClock

set_option maxHeartbeats 0 in
theorem c30rTod5_the_same_actual_extreme_end_uses_its_original_fixed_causal_window_to_bound_every_recentered_native_root_before_any_parameter_band_is_chosen
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (B:ActualGraphNativeLogClockCollars Q I)(e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))
    (er:∀i,(B.room i:Set Q)=(e i).source)(de:∀i,B.depth i=fun q=>(e i q).1)
    (sep:Pairwise (Disjoint on (fun i=>(e i).source)))(i:I)[CompactSpace (Y i)]
    (d₀ start:ℝ)(dp:0<d₀)
    (tail:∀s>start,∀y:Y i,(s,y)∈(e i).target):
    ∃ b:ℝ, max start (B.start i)<b ∧ Real.exp (-b)<d₀ ∧
    let rim:=(e i).symm '' ({b}×ˢ(univ:Set (Y i)))
    IsCompact rim ∧ (∀a∈(e i).source,(e i a).1=b→a∈rim) ∧
    ∀(T₀:ℝ)(U₀:Set Q)(site₀:Q),site₀∈U₀→∀(fixed₀:Q),rim⊆U₀→
    ∀(c bcut:I→ℝ)(p:I→OpenPartialHomeomorph ℝ ℝ)
      (θ:∀k,J k→OpenPartialHomeomorph (Y k) Ω)
      (φ:I→ℝ→ℝ)(X:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
      (A:ActualFillingOriginalInteriorAndTerminalCharts
        (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σk,J k) Ω)
      (R:C30RTod5ActualSameTruncationShellRoster A L I)(band:Set ℝ)
      (P:C30RTod5OriginalAngularCapSeed R band)(W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R band)
      (ss:ℝ),ss∈band→b+Real.log 4<c i→b≤bcut i→
    (∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)→
    (∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)→
    R.side i=Subtype.val ⁻¹' (e i).source→R.label=Sigma.fst→
    (∀s,φ i s=P.gapUnits i*(Real.exp (-s)-Real.exp (-c i)))→
    (p i).source=Ioi (bcut i)→(∀s,p i s=P.gapUnits i*(Real.exp (-s)-Real.exp (-c i)))→
    (∀j,W.model j=P.producesIntrinsicCaps.writtenModel j)→P.kind i=.degenerate→
    P.timeUnits i=1→P.scale i=4*Real.exp (-c i)→R.lo i=P.gapUnits i*(4*Real.exp (-c i))/4→
    (∀(a:J i),let j:Σk,J k:=⟨i,a⟩
      let Γ:=fun θ:Ω=>P.Γ j (ss,θ)
      let γ:=c30rTod5WrittenSymmetricPlaneGram (fun θ:Ω=>P.γ j (ss,θ))
      let Y':=fun θ:Ω=>P.Y j (ss,θ)
      let V:=fun θ:Ω=>P.W j (ss,θ)
      ∀z∈Prod.snd '' (A.terminal j).target,
       0<Γ z ∧ 0<(γ z).det ∧ DifferentiableAt ℝ Γ z ∧
       DifferentiableAt ℝ (fun y=>Real.sqrt (γ y).det) z ∧ DifferentiableAt ℝ V z ∧ DifferentiableAt ℝ Y' z ∧
       fderiv ℝ Γ z (V z)=0 ∧ fderiv ℝ Γ z (Y' z)=0 ∧
       c30rTod5ActualPlaneVectorDivergence (fun y=>Real.sqrt (γ y).det • V y) z=0 ∧
       c30rTod5ActualPlaneVectorDivergence (fun y=>Real.sqrt (γ y).det • Y' y) z=0)→
    ∀(old:Bool×Q)(terminal:Σk,J k),
    let K:=c30rTod5SameOriginalCut e c
    let d:=X.radius∘(Subtype.val:K→Q)
    let D:=ActualFillingDouble d
    let C:=A.closedWrittenDoubleCover.repackNative L
    letI:=C.sameChartedSpace d
    letI:=C.sameDoubleIsManifold d
    let Z:=W.actualWholePhysicalFill old terminal
    let D₀:Set D:={x|x.val.2.val∈(e i).source ∧ b≤(e i x.val.2.val).1}
    ∀[T2Space D][PreconnectedSpace D],
    (∀x∈interior D₀,∀(j:J i)(a:Bool×Q),x∈R.physicalRoom (.switch ⟨i,j⟩ a)→
      R.lo i≤d x.val.2→d x.val.2≤R.hi i→
      C30RTod5ActualExtremeNonpureEndPowerFrame (X:=X) W old terminal i ss x)→
    (∀x∈interior D₀,R.hi i<d x.val.2→
      C30RTod5ActualExtremeNonpureEndPowerFrame (X:=X) W old terminal i ss x)→
    ∀(A':ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A')
      (dir:C30RTod5PhysicalFutureAffineColumn A' F ss)(u:D→ᵇℝ)(site fixed:K),site.val=site₀→fixed.val=fixed₀→
    C30RTod5ActualNormalizedSharpZero F (actualFillingDoubleIncl d true site) ss u→
    (∀p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A'.chart p).symm (A'.chart p).target)→
    (∀p y,y∈(A'.chart p).target→∃L:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀a b,actualFillingPair4 (F.G ss p y) a b=graphMinkowskiPair (L a) (L b))→
    (∃p:D,let y:=A'.chart p p;let G:=(F.nativeSharp ss).metricAt 0 p;let z:=actualFillingNativeADMRead p y
      let W:=actualAxisRepack.symm ((1:ℝ),dir.v p y)
      chartB G z (eAxis 0) (eAxis 0)<0 ∧ chartB G z W (eAxis 0)<0)→
    (∀x:D,u (actualFillingDoubleReflect d x)=u x)→
    (∀q:K,q.val∈U₀→C30RTod5TrueSharpFilledTimelikeChain A' F ss dir
        (-T₀,actualFillingDoubleIncl d true fixed) (0,actualFillingDoubleIncl d true q) ∧
      C30RTod5TrueSharpFilledTimelikeChain A' F ss dir
        (0,actualFillingDoubleIncl d true q) (T₀,actualFillingDoubleIncl d true fixed))→
    ∀(j:D→C30RTod5SignedFillIndex H (Σk,J k)),
    (∀x,A'.chart x=C.chart (j x))→(∀x y,F.G ss x y=Z.actualTensor ss (j x) y)→
    ∀x∈D₀,|u x|≤2*T₀+17*(Real.exp (-(e i x.val.2.val).1))^(-(1/2:ℝ)):=by
  classical
  obtain ⟨b,early,small,rimC,rimRead,pay⟩:=
    c30rTod5_the_true_closed_shoulders_and_unchanged_extreme_pages_pay_their_whole_solved_height_on_the_same_fixed_original_reference_sphere
      (J:=J) N Qe B e er de sep i d₀ start dp tail
  refine ⟨b,early,small,?_⟩
  intro rim
  refine ⟨rimC,rimRead,?_⟩
  intro T₀ U₀ site₀ siteU fixed₀ rimU c bcut p θ φ X L A R band P W ss hs late deep dom rd side tag gap ps prad install
    kind clock scale low angular old terminal K d D C Z D₀ tst pre closed uncut A' F dir u site fixed siteRead fixedRead root inv lor orient even paths j atlas field
  letI:ChartedSpace SpaceModel D:=C.sameChartedSpace d
  letI:IsManifold CutModel ∞ D:=C.sameDoubleIsManifold d
  letI:T2Space D:=tst
  letI:PreconnectedSpace D:=pre
  have cSite:site.val∈U₀:=siteRead.symm ▸ siteU
  have parity(q:K):u (actualFillingDoubleIncl d false q)=u (actualFillingDoubleIncl d true q):=by
    have e:=even (actualFillingDoubleIncl d true q)
    rw [actualFillingDouble_reflection_reads_same_incl,show (!true)=false by rfl] at e
    exact e
  have price:=c30rTod5_the_same_two_fixed_original_causal_events_give_the_common_height_on_both_copies_after_normalizing_at_its_one_true_original_point
    (D₁:=D) (actualFillingDoubleIncl d) A' F ss dir u site fixed {p:K|p.val∈U₀} cSite T₀ root inv lor orient parity paths
  apply pay c bcut p θ φ X L A R band P W ss hs late deep dom rd side tag gap ps prad install kind clock scale low angular
      old terminal closed uncut A' F (actualFillingDoubleIncl d true site) u root inv j atlas field (2*T₀)
  intro x hx depth
  have hq:x.val.2.val∈U₀:=rimU (rimRead _ hx.1 depth)
  obtain ⟨⟨bside,q⟩,eq⟩:=x.property
  have xe:actualFillingDoubleIncl d bside q=x:=Subtype.ext eq
  have same:q.val=x.val.2.val:=congrArg (fun a:ℝ×K=>a.2.val) eq
  rw [←xe]
  have qU:q.val∈U₀:=by
    rw [same]
    exact hq
  exact price bside q qU

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_two_fixed_original_causal_events_give_the_common_height_on_both_copies_after_normalizing_at_its_one_true_original_point
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_extreme_end_uses_its_original_fixed_causal_window_to_bound_every_recentered_native_root_before_any_parameter_band_is_chosen
