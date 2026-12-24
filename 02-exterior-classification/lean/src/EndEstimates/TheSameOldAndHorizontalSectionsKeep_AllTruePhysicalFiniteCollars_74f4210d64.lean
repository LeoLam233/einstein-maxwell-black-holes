import C30RTod6OneAndTheSamePhysicalExteriorKeepsItsOriginalJacobiPowerHeightsWithItsActualUncutHorizontalLimitAndTheIdenticalCountedRoster
import C30RTod6TheSingleAlreadyChosenUncutHorizontalSectionKeepsEveryGenuineSubcriticalHeightPowerOnItsOwnOriginalDegenerateEndsR3
import C30RSeatSpin.OriginalPhysicalTheSameFinalCofinalSequenceGivesAllActualPositiveFiniteEndCollarsAndTheirOwnRawPhysicalSignedRoomsR2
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

/-- Intrinsic one-cycle payment on one named physical angular label. -/
def C30RTod6ActualRimLabelHasAllItsOneCycleFillers (Y:Type*)[TopologicalSpace Y]:Prop:=
  ∀z:NativeChain Y 1,nativeDel1 Y z=0→∃v:NativeChain Y 2,nativeDel2 Y v=z

/-- The common depth coordinate owns the original graph height, independently of which clock normalized that graph. -/
def C30RTod6TrueOriginalHeightPowersAtOneUnchangedRim {Q Y:Type*}[TopologicalSpace Q][TopologicalSpace Y]
    (e:OpenPartialHomeomorph Q (ℝ×Y))(l:ℝ)(u:Q→ℝ):Prop:=
  ∀β∈Ioo (0:ℝ) 1,∃b A:ℝ,l<b ∧ 0≤A ∧ ∀p∈e.source,b≤(e p).1→
    |u p|≤A+(1+32*β)*(Real.exp (-(e p).1))^(-β)

/-- The stationary time zero and its Ernst triple refer to this very same counted clock. -/
def C30RTod6OriginalZeroClockAndTraceAtOneRim (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    {Y:Type*}[TopologicalSpace Y](e:OpenPartialHomeomorph (C30RBase H) (ℝ×Y))(J:ℝ→Y→M)(l:ℝ)(t:Y→ℝ×ℝ×ℝ):Prop:=
    (∀v>l,∀y,(N.product (0,e.symm (v,y))).val=J v y) ∧
    (∀y,Tendsto (fun v:ℝ=>let m:=J v y;(Qe.a m,Qe.b m,Qe.ψ m)) atTop (𝓝 (t y)))

set_option maxRecDepth 16384 in
theorem c30rTod6_one_original_roster_of_the_same_unit_and_uncut_sections_keeps_every_genuine_positive_collar_and_both_actual_extreme_height_rates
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
    (q₀:C30RBase H)(wOld w:C30RBase H→ℝ)
    (qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (phys:∀i,OriginalCountedTerminalFieldsReadOnThisGlobalClocksActualLocalTimeAndZeroSection R P i (D i) (e i) (U i).time.t (J₀ i))
    (raw:∀x∈H.outside,c30rOriginalF H x<1)(cw:Continuous w)
    (paid:C30RTod6TheseTwoNativeSectionsKeepTheirOneCommonOriginalRimRosterAndBothActualSolutionFamilies H N adm Qe R P D old e U J₀ eAF q₀ wOld w)
    (good:letI:=H.actualOrbitChartedSpace;letI:=H.actualOrbitIsManifold;
      ContMDiff CutModel RModel ∞ w ∧
      ∀p,c30rZeroPhysicalGraphLaw N Qe p (c30rNativeHeight H w p)):
    let Q:=C30RBase H
    let I:=edgeComponents R.sectionSet
    let Y(i:I):=↥i.val
    let Idx:=Option I
    let Ang:=C30RTod5SharpRimAngle Y
    let Nov:=C30RTod5SharpRimVectorModel (I:=I)
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
    ∃T:M→ℝ,ContMDiffOn STModel RModel ∞ T H.outside ∧ (∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p)) ∧
    ∃(B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)(a:Idx→ℝ)(κ:I→ℝ),
      (∀i:I,0≤κ i) ∧ (∀i:I,B.log (some i)=(U i).chart ∧ B.ch (some i)=(U i).charted) ∧
      letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
      letI(i:I):ChartedSpace Ω (Ang (some i)):=B.ch (some i)
      letI(i:I):ChartedSpace Ω (Y i):=B.ch (some i)
      ∃(X:∀i:I,C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))
        (phase:∀i:I,C30RTod5ActualCommonCapAngularPhase (X i)) (tr:∀i:I,Y i→ℝ×ℝ×ℝ),
        (∀i,OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uM}
          adm N Qe R P i (D i) (e i) (U i).chart (J₀ i) (U i).time.t (a (some i))
          (B.ch (some i)) (κ i) (X i) (phase i) (B.angle (some i))) ∧
        (∀i:I,C30RTod6OriginalZeroClockAndTraceAtOneRim H N Qe (U i).chart (J₀ i) (a (some i)) (tr i)) ∧
        (∀i:I,C30RTod6ActualRimLabelHasAllItsOneCycleFillers (Y i)) ∧
        (∀i:I,0<κ i→C30RTod2PositiveUncutSectionHasItsWholeOriginalRegularCollarAndItsSameLocalActualPhysicalWriters H N Qe
            (B.ch (some i)) (B.log (some i)) (U i).chart (D i).P (phase i).action (phase i).ang (κ i) (a (some i)) w) ∧
        (∀i:I,κ i=0→C30RTod6TrueOriginalHeightPowersAtOneUnchangedRim (U i).chart (a (some i)) wOld) ∧
        ∀i:I,κ i=0→C30RTod6TrueOriginalHeightPowersAtOneUnchangedRim (U i).chart (a (some i)) w:=by
  classical
  let Q:=C30RBase H
  letI:ChartedSpace SM Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  letI:T2Space Q:=H.actualOutsideOrbitT2
  letI:SecondCountableTopology Q:=H.actualOutsideOrbitSecondCountable
  obtain ⟨ws,law⟩:=good
  let I:=edgeComponents R.sectionSet
  let Y(i:I):=↥i.val
  let Idx:=Option I
  let Ang:=C30RTod5SharpRimAngle Y
  let Nov:=C30RTod5SharpRimVectorModel (I:=I)
  obtain ⟨fin,cp,C,B,T,a,L,κ,p₀,j₀,logs,rooms,depth,srcAF,rdAF,tS,tRead,zeroN,man,kp,dom,mc,X,phase,G,tr,own,ins,limits,atOne,zGoods,unitH,s,b,c,early,orig,dur,bandOpen,tend,grows,st,u,seq,seqMono,roots,compactBoth,convergence⟩:=paid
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
  letI:T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  have parts:=H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed
  have conn(i:I):IsConnected i.val:=by
    obtain ⟨x,hx⟩:=i.property
    exact hx ▸ ((parts.2.1 x).2.2).1
  letI(i:I):Nonempty (Y i):=nonempty_subtype.mpr (conn i).nonempty
  have dense:=seqMono.tendsto_atTop
  have boundary(S:Set Q)(sc:IsCompact S):∃B₀:ℝ,∀ᶠ n in atTop,∀p∈S,
      p∈(pin (seq n)).source ∧ |u (seq n) (pin (seq n) p)|≤B₀:=by
    obtain ⟨B₀,hp⟩:=compactBoth S sc
    exact ⟨B₀,dense.eventually hp⟩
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
  have originalCycles(i:I):∀z:NativeChain (Y i) 1,nativeDel1 (Y i) z=0→∃v:NativeChain (Y i) 2,nativeDel2 (Y i) v=z:=by
    let base(j:Idx):ℝ:=max (C.start j) (B.base j)
    let b(j:Idx):ℝ:=max (C.start j) (max (B.base j) (a j))+(0:ℕ)+1
    let c(j:Idx):ℝ:=b j+1+Real.log 8+1
    obtain ⟨φ,p,v,Z,A,Rc,height,_⟩:=dom.1 0
    have deeper(j:Idx):base j<c j:=by
      have hb:base j≤b j:=max_le (height j).1 (height j).2.2.le
      have logp:0<Real.log (8:ℝ):=Real.log_pos (by norm_num)
      exact hb.trans_lt (by dsimp only [c];linarith only [logp])
    have high(j:Idx)(d:ℝ)(jd:base j<d):IsClosed {q:Q|q∈(B.log j).source ∧ d≤(B.log j q).1}:=by
      change IsClosed ((B.log j).source∩(fun q=>(B.log j q).1) ⁻¹' Ici d)
      rw [←rooms j,←depth j]
      exact C.closedHigh j d ((le_max_left _ _).trans jd.le)
    have oldCut:IsCompact (⋃j,originalNativeLogStrictDepth (B.log j) (c j))ᶜ:=by
      change IsCompact (c30rTod5SameOriginalCut B.log c)
      exact Z.compactCut
    obtain ⟨y,hy⟩:=(conn i).nonempty
    exact the_actual_old_Doc_and_its_literal_finite_log_roster_pay_every_one_cycle_of_each_original_angular_label_before_any_sphere_assumption
      H τ N B.log B.base base c B.target (fun j=>le_max_right _ _) deeper high
      sep oldCut (some i) ⟨y,hy⟩
  refine ⟨T,tS,tRead,B,a,κ,fun i=>(kp i).1,logs,X,phase,tr,own,fun i=>⟨zeroN i,limits i⟩,originalCycles,?_,unitH,?_⟩
  · intro i ip
    let j:Idx:=some i
    have pos:=c30rTod6_every_actual_positive_gravity_cap_in_the_original_counted_roster_has_its_own_closed_parameter_height_bound_from_only_the_true_two_page_rim_trace
      R adm N Qe qa qb qψ P i (D i) (e i) (U i) (J₀ i) (a j) (κ i) ip (kp i).2 B (logs i).1 (logs i).2.symm (zeroN i) C rooms depth
      (X i) (phase i) (own i) G tre (fun y=>⟨(ins i 1 y).1,(ins i 1 y).2.1,(ins i 1 y).2.2.1⟩) (limits i) 1 zero_lt_one
    obtain ⟨sectors,travel⟩:=c30rTod2_the_original_selected_ordinary_and_both_mixed_caps_supply_their_actual_sector_and_same_original_signed_four_field_writer
      R adm N Qe qa qb qψ P i (D i) (e i) (U i) (J₀ i) (a j) (κ i) ip (kp i).2 B (logs i).1 (logs i).2.symm
      (zeroN i) (phys i) (fun q=>raw _ (N.product (0,q)).property) (X i) (phase i) (own i)
    have target(t:ℝ)(ht:a j<t)(y:Y i):(t,y)∈(B.log j).target:=by
      rw [(logs i).1,(U i).target]
      exact ⟨((U i).deep.le.trans (kp i).2).trans_lt ht,mem_univ _⟩
    have stage:=c30rTod6_the_actual_positive_roots_give_their_signed_final_limit_on_the_preassigned_chart_and_the_same_cap_time_hand_without_an_angular_reselection
      R N Qe i (D i) (a j) κ ip C B target sep raw G tre pos (mc i) (X i) (phase i) travel
    obtain ⟨⟨bd,B₀,bp,hp⟩,allAngles⟩:=stage L p₀ j₀ (fun n=>s (seq n)) (fun n=>s (seq n))
        (fun n=>(bandOpen (seq n)).1.le) (fun n=>⟨le_rfl,(bandOpen (seq n)).2.le⟩)
        (fun n=>b (seq n)) (fun n=>c (seq n)) (fun n=>early (seq n)) (fun n=>orig (seq n)) (fun n=>dur (seq n))
        (fun n=>st (seq n)) ((grows j).comp dense) (fun n=>base (seq n)) (fun n=>u (seq n)) (fun n=>roots (seq n))
        boundary (tend.comp dense) w cw (fun p=>(convergence p).1)
    have localAll(y:Y i):
        C30RTod2PositiveEndLocalRegisteredSameFinalRootAndRawFields H N Qe
          (B.ch (some i)) (B.log (some i)) (D i).P (phase i).action (phase i).ang (κ i) (a j) w B₀ y:=by
      obtain ⟨k,X',g,g₁,O,sign,μ,ν,sameHand,ss,up,vp,inv,phaseEq,atK,ki,kf,realSector,rawFields⟩:=sectors y
      have original:=allAngles y k X' g g₁ O sign μ ν sameHand ss up vp inv phaseEq atK ki realSector
      have limit:=c30rTod6_the_true_signed_finite_unscaled_room_of_the_existing_uncut_section_has_one_complete_punctured_product_on_which_its_original_meridian_is_bounded_and_its_radial_derivative_is_positive
        Qe N (B.log j) k (D i).P X' g (κ i) μ ν sign (k y) w bd B₀ ss hp original
      subst sign
      exact ⟨k,X',g,g₁,O,μ,ν,atK,ki,kf,phaseEq,up,vp,inv,realSector,limit,rawFields⟩
    have actualRooms(y:Y i):∃(k:OpenPartialHomeomorph (Y i) Ω)(X:ST→M)(g:ℝ→Cov2)(g₁:Cov2)(W:Opens ST)(μ ν:ℝ),
        y∈k.source ∧ C30RTod6SamePhysicalPositiveSectorForAnOriginalUncutEnd Qe N (B.log j) k (D i).P X g g₁ W (κ i) μ ν (phase i).ang (a j) (k y) ∧
        C30RTod6TheTrueUnscaledSignedLimitHasAnEntireRegularInvertibleMeridianProduct Qe N (B.log j) k (D i).P X g (κ i) μ ν (phase i).ang (k y) w B₀:=by
      obtain ⟨k,X',g,g₁,W,μ,ν,yK,_,_,_,_,_,_,s,l,_⟩:=localAll y
      exact ⟨k,X',g,g₁,W,μ,ν,yK,s,l⟩
    let y₀:Y i:=Classical.choice (inferInstance:Nonempty (Y i))
    obtain ⟨_,_,_,_,_,σ,_,_,hand,sq,_,_,_,eq,_,_,_,_,_⟩:=sectors y₀
    subst σ
    have cont:Continuous (fun z:ℝ×Y i=>(D i).P.eval z.1 z.2):=by
      rw [←eq]
      change Continuous (fun z:ℝ×Y i=>(phase i).action.eval ((phase i).ang*((phase i).ang*z.1)) z.2)
      exact (phase i).smooth.continuous.comp ((continuous_const.mul (continuous_const.mul continuous_fst)).prodMk continuous_snd)
    have collar:=c30rTod2_one_actual_positive_finite_end_of_the_original_uncut_solution_builds_its_own_whole_bounded_material_roof_and_true_cofinal_reflecting_collar
      (Y:=Y i) C j N Qe (B.log j) (D i).P cont (rooms j) (depth j) w raw (κ i) (phase i).ang (a j) bd B₀ bp sq target hp actualRooms ws law
    exact ⟨bd,B₀,bp,sq,(by simpa only [(logs i).1] using hp),collar,localAll⟩
  · intro i zi exponent power
    obtain ⟨ep,exlt⟩:=power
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
#print axioms EMClassification.Tod4.c30rTod6_one_original_roster_of_the_same_unit_and_uncut_sections_keeps_every_genuine_positive_collar_and_both_actual_extreme_height_rates
