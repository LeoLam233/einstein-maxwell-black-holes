import C30RTod6TheOriginalPhysicalExteriorAndItsOwnPositiveFillingBandsProduceOneUncutPositiveMaximalHorizontalSectionWithAllItsInnerLapseTraces
import C30RTod6TheSameMeasuredExtremalEndAndItsOwnLiteralFillingSolveEverySubcriticalPowerAtOnePhysicalRadiusIndependentOfTheShrinkingParameter

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace Matrix ContinuousLinearMap MeasureTheory
open C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.Recovery Tod3.StationaryPrimitive Tod3.SpinClifford
open Tod3.SpinObstruction.C30RSeatSpin
open scoped ContDiff Topology Manifold NNReal BoundedContinuousFunction BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "SM" => SpaceModel
local notation "ST" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace ST M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace SM S][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The original degenerate end of this very graph has the quantitative
power for each prescribed exponent. The physical generating cap, all its
marked clocks and the number κ are returned along with that conclusion;
a new limiting graph or a new diagonal is never selected. -/
theorem c30rTod6_the_very_same_uncut_horizontal_section_inherits_every_subcritical_original_extreme_height_power_from_its_own_shrinking_physical_roots
    (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}
    (N adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (R:OriginalC30RSignedDegreeSection H)
    (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (D:∀i:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R i)
    (old:ActualGraphNativeLogClockCollars (C30RBase H) (Option (edgeComponents R.sectionSet)))
    (e:∀i:edgeComponents R.sectionSet,OpenPartialHomeomorph (C30RBase H) (ℝ×↥i.val))
    (U:∀i:edgeComponents R.sectionSet,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥i.val) old (some i))
    (J₀:∀i:edgeComponents R.sectionSet,ℝ→↥i.val→M)
    (eAF:OpenPartialHomeomorph (C30RBase H) (ℝ×ActualEndUnitSphere))
    (q₀:C30RBase H)(w:C30RBase H→ℝ)
    (paid:C30RTod6TheUncutHeightKeepsItsOwnConvergentSequenceOfActualMarkedSharpFillings H N adm Qe R P D old e U J₀ eAF q₀ w):
    let Q:=C30RBase H
    let I:=edgeComponents R.sectionSet
    let Y(i:I):=↥i.val
    let Idx:=Option I
    let Ang:=C30RTod5SharpRimAngle Y
    let Nov:=C30RTod5SharpRimVectorModel (I:=I)
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
    ∃(B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)(a:Idx→ℝ)(κ:I→ℝ),
      (∀i:I,B.log (some i)=(U i).chart ∧ B.ch (some i)=(U i).charted) ∧
      letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
      letI(i:I):ChartedSpace Ω (Y i):=B.ch (some i)
      ∃(X:∀i:I,C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))
        (phase:∀i:I,C30RTod5ActualCommonCapAngularPhase (X i)),
        (∀i,OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uM}
          adm N Qe R P i (D i) (e i) (U i).chart (J₀ i) (U i).time.t (a (some i))
          (B.ch (some i)) (κ i) (X i) (phase i) (B.angle (some i))) ∧
        ∀i:I,κ i=0→∀exponent:ℝ,0<exponent→exponent<1→
          ∃b B₀:ℝ,a (some i)<b ∧ 0≤B₀ ∧
          ∀p∈(U i).chart.source,b≤((U i).chart p).1→
            |w p|≤B₀+(1+32*exponent)*(Real.exp (-((U i).chart p).1))^(-exponent):=by
  classical
  let Q:=C30RBase H
  letI:ChartedSpace SM Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  letI:T2Space Q:=H.actualOutsideOrbitT2
  letI:SecondCountableTopology Q:=H.actualOutsideOrbitSecondCountable
  let I:=edgeComponents R.sectionSet
  let Y(i:I):=↥i.val
  let Idx:=Option I
  let Ang:=C30RTod5SharpRimAngle Y
  let Nov:=C30RTod5SharpRimVectorModel (I:=I)
  obtain ⟨fin,cp,C,B,T,a,L,κ,p₀,j₀,logs,rooms,depth,srcAF,rdAF,tS,tRead,zeroN,man,kp,dom,mc,X,phase,G,tr,own,ins,limits,atOne,zGoods,s,b,c,early,orig,dur,bandOpen,tend,grows,st,u,seq,seqMono,roots,compactBoth,convergence⟩:=paid
  letI:Finite I:=fin
  letI:Fintype I:=Fintype.ofFinite I
  letI:Fintype Idx:=Fintype.ofFinite Idx
  letI(i:I):CompactSpace (Y i):=cp i
  letI:∀j:Idx,ChartedSpace (Nov j) (Ang j):=B.ch
  letI(i:I):ChartedSpace Ω (Y i):=B.ch (some i)
  letI(i:I):IsManifold I₂ ∞ (Y i):=mc i
  let tre:∀j:Idx,Ang j→ℝ×ℝ×ℝ:=fun j=>Option.casesOn (motive:=fun k:Idx=>Ang k→ℝ×ℝ×ℝ) j (fun _=>0) tr
  have sep:Pairwise (Disjoint on (fun j:Idx=>(B.log j).source)):=by
    intro x y neq
    change Disjoint (B.log x).source (B.log y).source
    rw [←rooms x,←rooms y]
    exact C.separate x y neq
  let cut(n:ℕ):=c30rTod2ReadyActualPhaseCut B (c n)
  let d:=fun n=>(st n).X.radius ∘ (Subtype.val:cut n→Q)
  let E(n:ℕ):=ActualFillingDouble (d n)
  let chart(n:ℕ):=(st n).A.closedWrittenDoubleCover.repackNative L
  letI(n:ℕ):ChartedSpace SM (E n):=(chart n).sameChartedSpace (d n)
  letI(n:ℕ):IsManifold CutModel ∞ (E n):=(chart n).sameDoubleIsManifold (d n)
  let A:∀n,ActualSpatialMetricAtlas (E n):=fun n=>(st n).A'
  let F:∀n,C30RTod5ActualSameFillingSharpFamily (A n):=fun n=>(st n).F
  let pin:∀n,OpenPartialHomeomorph Q (E n):=fun n=>(st n).P
  let base(n:ℕ):E n:=pin n q₀
  have ac(n:ℕ)(p:E n):ContMDiffOn 𝓘(ℝ,SM) CutModel ∞ ((A n).chart p).symm ((A n).chart p).target:=by
    apply contMDiffOn_symm_of_mem_maximalAtlas
    rw [(st n).frameTag p]
    exact IsManifold.subset_maximalAtlas (I:=CutModel) (n:=∞) ⟨(st n).j p,rfl⟩
  letI(n:ℕ):CompactSpace (cut n):=isCompact_iff_compactSpace.mp (st n).X.compactCut
  letI(n:ℕ):ConnectedSpace (cut n):=isConnected_iff_connectedSpace.mp (st n).X.connectedCut
  letI(n:ℕ):CompactSpace (E n):=actualFillingDouble_compact (d n) (st n).A.dcont
  letI(n:ℕ):ConnectedSpace (E n):=actualFillingDouble_connected (d n) (st n).A.dcont (st n).X.nonemptyRim
  letI(n:ℕ):T2Space (E n):=inferInstanceAs (T2Space (ActualFillingDouble (d n)))
  letI(n:ℕ):SecondCountableTopology (E n):=inferInstanceAs (SecondCountableTopology (ActualFillingDouble (d n)))
  letI(n:ℕ):Nonempty (E n):=⟨base n⟩
  letI(n:ℕ):MeasurableSpace (E n):=borel (E n)
  letI(n:ℕ):BorelSpace (E n):=⟨rfl⟩
  letI(n:ℕ):IsFiniteMeasure (A n).volume:=by
    letI:PseudoMetricSpace (E n):=TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
    exact (c30rTod5_the_same_selected_double_chart_book_supplies_both_native_smooth_directions_and_its_own_actual_finite_volume
       (chart n) inferInstance inferInstance inferInstance inferInstance (base n) (A n) (st n).j (st n).frameTag).2.2
  have ahq(n:ℕ)(p:E n):ContMDiffOn CutModel 𝓘(ℝ,SM) ∞ ((A n).chart p) ((A n).chart p).source:=by
    apply contMDiffOn_of_mem_maximalAtlas
    rw [(st n).frameTag p]
    exact IsManifold.subset_maximalAtlas (I:=CutModel) (n:=∞) ⟨(st n).j p,rfl⟩
  have outer(n:ℕ):∃p:E n,∀v∈Icc (s n) (1:ℝ),let y:=(A n).chart p p;let Z:=(F n).G v p y
       ((Z⁻¹) 0 0<0 ∧ Z 0 0<0):=by
    obtain ⟨p,ev⟩:=(st n).outer
    exact ⟨p,fun v hv=>(ev ⟨v,hv⟩).2⟩
  refine ⟨B,a,κ,logs,X,phase,own,?_⟩
  intro i zi exponent ep exlt
  let j:Idx:=some i
  obtain ⟨head,angle,geo⟩:=zGoods ⟨i,zi⟩
  let phys:=Classical.choice geo
  have rimPrice:=c30rTod6_the_one_actual_zero_gravity_head_pays_each_subcritical_power_of_the_same_solved_graph_across_its_closed_retained_and_pure_parts
    R N Qe B C rooms depth sep i (D i) (a j) 0 exponent ep exlt (mc i)
    G tre (X i) head phys (fun y=>ins i 1 y) (atOne j)
  obtain ⟨bz,deep,earlier,rimC,rimRead,zPay⟩:=rimPrice
  let rim:Set Q:=(B.log j).symm '' ({bz}×ˢ(univ:Set (Y i)))
  obtain ⟨v,vv⟩:=compactBoth rim rimC
  let B₀:=max 0 v
  have sn(n:ℕ):s n∈Icc (s n) 1:=⟨le_rfl,(bandOpen n).2.le⟩
  have bl:a j<bz:=((le_max_left _ _).trans (le_max_right _ _)).trans_lt deep
  have hp:∀ᶠn in atTop,∀q∈(pin n).source,q∈(B.log j).source→bz≤(B.log j q).1→
      |u n (pin n q)|≤B₀+(1+32*exponent)*(Real.exp (-(B.log j q).1))^(-exponent):=by
    filter_upwards [vv,(grows j).eventually (eventually_ge_atTop bz)] with n trace above
    let S:=st n
    have before:bz+Real.log 4<c n j:=by
      have logs:Real.log (4:ℝ)≤Real.log 8:=Real.log_le_log (by norm_num) (by norm_num)
      change bz≤b n j at above
      linarith only [above,logs,S.Cstart j]
    have kind:S.cap.kind j=.degenerate:=(S.capRates j).1.trans (if_pos zi)
    have tim:S.cap.timeUnits j=1:=(S.capRates j).2.2.2.2
    have sca:S.cap.scale j=4*Real.exp (-c n j):=(S.capRates j).2.2.1
    have slo:S.R.lo j=S.cap.gapUnits j*(4*Real.exp (-c n j))/4:=by
      rw [(S.scales j).1,←(S.capRates j).2.2.2.1]
      simp only [show c30rTod5IsOriginalAFLabel j=false from rfl,Bool.false_eq_true,if_false]
      change S.cap.gapUnits j*((4*Real.exp (-c n j))/4)=S.cap.gapUnits j*(4*Real.exp (-c n j))/4
      ring
    have shi:S.R.hi j=3*S.cap.gapUnits j*(4*Real.exp (-c n j))/4:=by
      rw [(S.scales j).2.1,←(S.capRates j).2.2.2.1]
      simp only [show c30rTod5IsOriginalAFLabel j=false from rfl,Bool.false_eq_true,if_false]
      change S.cap.gapUnits j*(3*(4*Real.exp (-c n j))/4)=3*S.cap.gapUnits j*(4*Real.exp (-c n j))/4
      ring
    have oldGap(t:ℝ):S.φ j t=S.cap.gapUnits j*(Real.exp (-t)-Real.exp (-c n j)):=S.gapRead j t
    have newGap(t:ℝ):S.plog j t=S.cap.gapUnits j*(Real.exp (-t)-Real.exp (-c n j)):=
      ((S.radial j).2.2.2.2.2 t).trans (oldGap t)
    have outside(t:ℝ)(ht:t∈Icc (s n) (1:ℝ)):∃p,(F n).G t p ((A n).chart p p) 0 0<0:=by
      obtain ⟨p,ev⟩:=outer n
      exact ⟨p,(ev t ht).2⟩
    have refl:=c30rTod2_the_literal_original_canonical_filling_in_the_common_continuation_atlas_produces_its_same_native_reflection_and_even_solved_graphs_and_comparison_angles
      N Qe (d n) S.A L S.R (Icc (s n) 1) S.W S.cap S.installed p₀ j₀ (A n) (F n) S.j S.frameTag S.readAll (ac n) (ahq n) S.lor outside
    have even:=refl.2.1 (s n) (sn n) (base n) (u n) (roots n)
    have both(x:E n)(xs:x.val.2.val∈(B.log j).source)(atR:(B.log j x.val.2.val).1=bz):|u n x|≤B₀:=by
      have here:x.val.2.val∈rim:=rimRead _ xs atR
      obtain ⟨⟨hand,y⟩,eqp⟩:=x.property
      have xe:actualFillingDoubleIncl (d n) hand y=x:=Subtype.ext eqp
      have sy:y.val=x.val.2.val:=congrArg (fun z:ℝ×cut n=>z.2.val) eqp
      have yr:y.val∈rim:=by rw [sy];exact here
      obtain ⟨yp,yv⟩:=trace y.val yr
      have pr:pin n y.val=actualFillingDoubleIncl (d n) true y:=(S.incl y.val yp).1
      have plus:|u n (actualFillingDoubleIncl (d n) true y)|≤B₀:=by rw [←pr];exact yv.trans (le_max_right _ _)
      rw [←xe]
      cases hand with
      | true=>exact plus
      | false=>
        have q:=even (actualFillingDoubleIncl (d n) true y)
        change u n (actualFillingDoubleReflect (d n) (actualFillingDoubleIncl (d n) true y))=u n (actualFillingDoubleIncl (d n) true y) at q
        rw [actualFillingDouble_reflection_reads_same_incl,show (!true)=false by rfl] at q
        rw [q];exact plus
    have bound:=zPay (c n) (b n) S.plog S.φ S.X L S.A S.R (Icc (s n) (1:ℝ)) S.cap S.W
      ⟨(bandOpen n).2.le,le_rfl⟩ before above S.sourceRead S.entryRead S.targetRead (S.sides j) S.label oldGap
      (S.radial j).2.2.2.2.1 newGap S.installed kind tim sca slo shi S.capFields
      (s n) (sn n) ⟨(bandOpen n).1.le,(bandOpen n).2.le⟩ p₀ j₀ (A n) (F n) (base n) (u n) (roots n) (ac n) S.j S.frameTag (S.readAll (s n) (sn n)) B₀
      (fun x hx ht=>both x hx.1 ht)
    intro q qp qe qd
    have epoint:(pin n q).val.2.val=q:=by rw [show pin n q=actualFillingDoubleIncl (d n) true ⟨q,S.ret qp⟩ from (S.incl q qp).1];rfl
    have ps:(pin n q).val.2.val∈(B.log j).source ∧ bz≤(B.log j (pin n q).val.2.val).1:=by rw [epoint];exact ⟨qe,qd⟩
    have hv:=bound (pin n q) ps
    change |u n (pin n q)|≤B₀+(1+32*exponent)*(Real.exp (-(B.log j (pin n q).val.2.val).1))^(-exponent) at hv
    rw [epoint] at hv
    exact hv
  refine ⟨bz,B₀,bl,le_max_left _ _,?_⟩
  intro p ps deepP
  have pS:p∈(B.log j).source:=by simpa only [j,(logs i).1] using ps
  have pd:bz≤(B.log j p).1:=by simpa only [j,(logs i).1] using deepP
  have pinLate:∀ᶠ n in atTop,p∈(pin n).source:=by
    obtain ⟨K,kn⟩:=compactBoth ({p}:Set Q) isCompact_singleton
    exact kn.mono (fun n h=>(h p (mem_singleton p)).1)
  have each:∀ᶠ n in atTop,
      |u n (pin n p)|≤B₀+(1+32*exponent)*(Real.exp (-(B.log j p).1))^(-exponent):=
    (hp.and pinLate).mono (fun n h=>h.1 p h.2 pS pd)
  have actual:=le_of_tendsto ((convergence p).1.abs) (seqMono.tendsto_atTop.eventually each)
  simpa only [j,(logs i).1] using actual
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_very_same_uncut_horizontal_section_inherits_every_subcritical_original_extreme_height_power_from_its_own_shrinking_physical_roots
