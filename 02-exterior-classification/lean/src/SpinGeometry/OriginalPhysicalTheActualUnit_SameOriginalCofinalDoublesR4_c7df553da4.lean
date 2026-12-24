import C30RSeatSpin.OriginalPhysicalTheActualPositiveBandInterfaceKeepsItsOriginalOldBookAndLiteralEarlierComparisonCutR3
import C30RSeatSpin.OriginalPhysicalTheActualPhysicalRadiiOfTheSamePhaseBookPayTheirExactMeasurementInterfacesR3
import C30RSeatSpin.OriginalPhysicalTheSameReadyPhaseRecordConsumesItsOwnNativeRimMeasurementsR9
import C30RSeatSpin.OriginalPhysicalTheSameActualDegenerateBandRootsPayAllFiniteSpheresWithOneOpenRetainedBufferR3
import C30RSeatSpin.OriginalPhysicalTheLiteralNativeLogEndRosterPaysEveryAngularCycleOnTheSameSlotOfItsActualCompactCut
import C30RTod6TheBareOriginalExteriorPaysTheInnerAndOuterObserverRoomsOfItsWholeShrinkingSharpFamilyOnTheIdenticalOneOldSolvedClockAndActualCap
import C30RTod5TheChosenZeroGravityHeadAndSameInstalledDoublePayItsWholeSolvedHeightFromOneEarlyOriginalRimR4
import C30RSeatSpin.OriginalClosedPhysicalAFDecompositionExactlyPaysItsCofinalCore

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



private abbrev c30rTod2TheDefaultFiniteOptionalEndRoster {I:Type*}[Fintype I] : Fintype (Option I):=inferInstance

set_option maxHeartbeats 0 in
/-- Close the positive band from the actual unit old book. The cofinal fills
and the three types of comparison mark all come from that one book. -/
theorem c30rTod2_the_same_unit_solved_book_itself_continues_every_positive_parameter_over_each_preassigned_original_compact
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel)(τ:ℝ)
    (book:C30RTod2TheActualSolvedOldBookAndEveryCofinalSharpBandKeepTheOriginalAngularManifold H core z₀ τ):
    C30RTod2TheActualUnitExteriorKeepsItsSameOldSolutionAndContinuesEveryPhysicalPositiveBand H core z₀ τ:=by
  classical
  let Q:=OrbitSpace H.flow H.outside
  letI:ChartedSpace SM Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  letI:T2Space Q:=H.actualOutsideOrbitT2
  letI:SecondCountableTopology Q:=H.actualOutsideOrbitSecondCountable
  letI:Fact (Module.finrank ℝ SM=2+1):=⟨finrank_euclideanSpace_fin⟩
  obtain ⟨Qe,adm,R,oe,ae,be,te,lip,origin,fin,P,D,old,e,U,J₀,C,N,T,eAF,k,r,B,a,L,κ,p₀,j₀,
    raw,unit,phys,strong,tS,tRead,tf,rp,AF,rad,na,nm,ne,nb,nt,ni,src,rd,logs,zeroN,innerGerm,rooms,depth,late,man,dom,
    X,phase,G,kp,owns,cancel,own,ins,out,polar,filled,solved⟩:=book
  let I:=edgeComponents R.sectionSet
  let Y(i:I):=↥i.val
  let Idx:=Option I
  let Ang:=C30RTod5SharpRimAngle Y
  let Nov:=C30RTod5SharpRimVectorModel (I:=I)
  letI:Finite I:=fin
  letI:Fintype I:=Fintype.ofFinite I
  letI:Fintype Idx:=Fintype.ofFinite Idx
  letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
  letI(i:I):ChartedSpace Ω (Y i):=B.ch (some i)
  letI(i:I):IsManifold I₂ ∞ (Y i):=man (some i)
  letI:T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  have parts:=H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed
  have conn(i:I):IsConnected i.val:=by
    obtain ⟨x,hx⟩:=i.property
    exact hx ▸ ((parts.2.1 x).2.2).1
  letI cp(i:I):CompactSpace (Y i):=by
    obtain ⟨x,hx⟩:=i.property
    exact isCompact_iff_compactSpace.mp (hx ▸ (parts.2.1 x).2.1)
  letI(i:I):Nonempty (Y i):=nonempty_subtype.mpr (conn i).nonempty
  letI(i:I):PreconnectedSpace (Y i):=isPreconnected_iff_preconnectedSpace.mp (conn i).isPreconnected
  letI(i:I):SecondCountableTopology (Y i):=ChartedSpace.secondCountable_of_sigmaCompact Ω (M:=Y i)
  letI noneChart : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Ang none):=B.ch none
  let direction:ActualEndUnitSphere:=⟨‖z₀.val‖⁻¹ • z₀.val,by
    have n:0<‖z₀.val‖:=(H.selectedEnd.R₀_pos.trans H.beyond_original_radius).trans z₀.property
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr n.le),inv_mul_cancel₀ n.ne']⟩
  have nonemptyAngles(j:Idx):Nonempty (Ang j):=by
    cases j with
    | none=>exact ⟨ULift.up direction⟩
    | some i=>exact inferInstanceAs (Nonempty (Y i))
  have compactAngles(j:Idx):CompactSpace (Ang j):=by
    cases j with
    | none=>exact inferInstanceAs (CompactSpace (ULift ActualEndUnitSphere))
    | some i=>exact inferInstanceAs (CompactSpace (Y i))
  have sep:Pairwise (Disjoint on (fun j:Idx=>(B.log j).source)):=by
    intro x y neq
    change Disjoint (B.log x).source (B.log y).source
    rw [←rooms x,←rooms y]
    exact C.separate x y neq
  have gap:∀x∈H.outside,c30rOriginalF H x<1:=by
    obtain ⟨h,z,zD,early,Kc,qi,calm,m,f,sol,zeroF,compact,far,inner,sub,w,σ,subm,ws,wzero,σS,graphs,geom,K,tag,trace,mass,inh,bound,deform⟩:=solved
    exact fun x hx=>(deform x hx).1
  have qa:=ne.trans ae
  have qb:=nb.trans be
  have qψ:=nt.trans te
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
  have innerAffine:∃w>0,∃α>0,∀ρ:I→ℝ,(∀i,ρ i∈Ioo (0:ℝ) w)→
      let Mref:=⋃i:I,Set.range (fun y:Y i=>(B.log (some i)).symm (-Real.log (ρ i),y))
      IsCompact Mref ∧ ∀q∈Mref,∀p:Q,q∈(extChartAt CutModel p).source→∀s∈Icc (0:ℝ) 1,
        α≤graphActualClockSquare (c30rGSharpFromOriginal N Qe p s) (axisRead 0) (c30rTod5OriginalLiftAt H p q 0):=by
    have events(i:I)(t:ℝ)(ht:a (some i)<t)(y:Y i):(N.product (0,(B.log (some i)).symm (t,y))).val=J₀ i t y:=by
      rw [(logs i).1];exact zeroN i t ht y
    have yt(i:I)(t:ℝ)(ht:a (some i)<t)(y:Y i):(t,y)∈(B.log (some i)).target:=by
      rw [(logs i).1,(U i).target]
      exact ⟨((U i).deep.trans_le (kp i).2).trans ht,mem_univ _⟩
    have germ(i:I)(t:ℝ)(ht:a (some i)<t)(y:Y i):
        T=ᶠ[𝓝 (N.product (0,(B.log (some i)).symm (t,y))).val] (U i).time.t:=by
      let E:=B.log (some i)
      let p:=E.symm (t,y)
      have rr:(0,p)=(T (N.product (0,p)).val,H.actualOrbitProjection (N.product (0,p))):=
        (N.product.symm_apply_apply (0,p)).symm.trans (tRead (N.product (0,p)))
      have proj:H.actualOrbitProjection (N.product (0,p))=p:=(congrArg Prod.snd rr).symm
      apply innerGerm i (N.product (0,p))
      · rw [proj];exact E.map_target (yt i t ht y)
      · rw [proj];change a (some i)<(E (E.symm (t,y))).1
        rw [E.right_inv (yt i t ht y)];exact ht
    have data(i:I):OriginalCountedEventHasUniformAllTimeCanonicalInverseClock Qe (U i).time.t (J₀ i):=by
      apply (c30rTod5_one_fixed_canonical_terminal_and_its_late_original_zero_reads_pay_the_entire_actual_inverse_clock_price
        adm N Qe R P i (D i) old (some i) (e i) (U i) (J₀ i) (a (some i)) (kp i).2 T tS tRead (zeroN i) ?_ (strong i)).1
      intro t ht y
      have actual:=germ i t ht y
      rwa [(logs i).1] at actual
    exact c30rTod6_one_actual_positive_pressure_controls_the_whole_original_compact_union_of_the_true_marked_inner_spheres_at_all_sharp_parameters_before_the_filling_and_the_sphere_radii_are_chosen
      N Qe (fun i:I=>B.log (some i)) (fun i=>a (some i)) T (fun i=>(U i).time.t) tS
      (fun t q=>(congrArg Prod.fst ((N.product.symm_apply_apply (t,q)).symm.trans (tRead (N.product (t,q))))).symm) J₀ yt events germ data
  refine ⟨Qe,adm,R,oe,ae,be,te,lip,origin,fin,P,D,old,e,U,J₀,C,N,T,eAF,k,r,B,a,L,κ,p₀,j₀,
    raw,unit,phys,strong,tS,tRead,tf,rp,AF,rad,na,nm,ne,nb,nt,ni,src,rd,logs,zeroN,innerGerm,rooms,depth,late,man,dom,
    X,phase,G,kp,owns,cancel,own,ins,out,polar,filled,?_,solved⟩
  intro δ dd Kstar KstarCompact
  let η:=δ/16
  have ηp:0<η:=div_pos dd.1 (by norm_num)
  have ηle:η≤1:=by dsimp only [η];linarith only [dd.2]
  have ηsmall:2*η+η^2<δ*(1+δ)^3/4:=by
    have p:η^2≤η:=by nlinarith only [mul_nonneg ηp.le (sub_nonneg.mpr ηle)]
    have c:1≤(1+δ)^3:=by nlinarith only [dd.1.le,sq_nonneg δ,pow_nonneg dd.1.le 3]
    have q:δ≤δ*(1+δ)^3:=le_mul_of_one_le_right dd.1.le c
    dsimp only [η] at p ⊢
    linarith only [p,q,dd.1]
  let bandBook:=filled δ dd.1 dd.2.le
  obtain ⟨m₀,tr₀,ma₀,dom₀,ann₀,lim₀,pos₀,ton₀,_⟩:=filled δ dd.1 dd.2.le
  let tre₀:∀j:Idx,Ang j→ℝ×ℝ×ℝ:=fun j=>j.casesOn (fun _=>0) tr₀
  let G'₀:=c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook G (fun j:Idx=>j.isSome) tre₀
  obtain ⟨flo,floPay⟩:=c30rTod2_the_actual_original_harmonic_marks_measure_their_own_radius_and_positive_killing_weight
    N Qe unit k eAF r rp AF rad T tS tRead B src rd
  obtain ⟨Kaf,KafCompact,afPay⟩:=c30rTod2_the_original_harmonic_height_and_lapse_are_paid_on_the_same_real_phase_ready_stage
    N Qe unit qa qb qψ δ dd.1 dd.2.le η ηp k eAF r rp AF rad B C (rooms none) (depth none) src rd sep
  let Pos:Type _:={i:I//0<κ i}
  have posPrepared(i:Pos):=c30rTod2_the_same_phase_stage_pays_the_true_positive_end_height_from_its_earlier_original_rim
    N Qe B C G tre₀ κ i.val i.property (max (a (some i.val)) (B.base (some i.val))) 1 ((pos₀ i.val i.property).1 1 zero_lt_one)
  choose posDepth posDeep posExp posCompact posPay using posPrepared
  let Zero:Type _:={i:I//κ i=0}
  -- The zero-gravity head and its independently fixed earlier barrier rim
  -- are supplied here, before choosing any stage or graph.
  have parameterPositive(s:ℝ)(ss:s∈Icc (0:ℝ) 1)(x:M)(hx:x∈H.outside):
      0<sharpQ (c30rSourceLambda s) (c30rOriginalF H x) ∧ 0<c30rSharpFactor Qe s x:=
    ⟨(sharp_parameters_positive _ _ (c30rLambda_price s ss).1 (c30rLambda_price s ss).2 (gap x hx)).1,
      (c30rGlobalSharpPrices Qe s ss x (gap x hx)).1⟩
  have zeroPrepared(j:Zero):
      letI : ChartedSpace Ω (Ang (some j.val)):=B.ch (some j.val)
      ∃head:C30RTod5OneActualZeroGravityFixedAlphaMeasurementBase (C:=Y j.val) N Qe (B.log (some j.val)) (D j.val).P (a (some j.val)),
        (B.angle (some j.val))=chartAt Ω ∧
        Nonempty (C30RTod5SameFixedAlphaHeadOwnsItsExtremePowerGeometry N Qe R j.val (D j.val) (B.log (some j.val))
           (a (some j.val)) head (X j.val) (tr₀ j.val)):=by
    let i:=j.val
    letI:IsManifold I₂ ∞ (Y i):=man (some i)
    have limAdm(y:Y i):Tendsto (fun v:ℝ=>let x:=J₀ i v y;(adm.electric x,adm.magnetic x,adm.twist x)) atTop (𝓝 (tr₀ i y)):=by
      simpa only [ae,be,te] using lim₀ i y
    have get :
        ∀(χ:ChartedSpace Ω (Y i))(E:OpenPartialHomeomorph Q (ℝ×Y i)),
        χ=(U i).charted→E=(U i).chart→
        letI:=χ
        ∀m:IsManifold I₂ ∞ (Y i),
        letI:=m
        ∀(X₀:C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))(ph:C30RTod5ActualCommonCapAngularPhase X₀)
          (θ:Y i→OpenPartialHomeomorph (Y i) Ω),
        OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uM}
          adm N Qe R P i (D i) (e i) (U i).chart (J₀ i) (U i).time.t (a (some i)) χ 0 X₀ ph θ→
        ∃head:C30RTod5OneActualZeroGravityFixedAlphaMeasurementBase (C:=Y i) N Qe E (D i).P (a (some i)),
          θ=chartAt Ω ∧
          Nonempty (C30RTod5SameFixedAlphaHeadOwnsItsExtremePowerGeometry N Qe R i (D i) E (a (some i)) head X₀ (tr₀ i)):=by
      intro χ E eqχ eqE
      subst χ
      subst E
      intro m X₀ ph θ selected
      exact c30rTod5_the_same_original_zero_gravity_head_and_its_own_native_gaussian_pay_the_retained_switch_and_pure_power_data_before_the_late_cut
        adm N Qe ae be te ne nb nt R P i (D i) old (U i) (e i) (J₀ i) (a (some i)) (tr₀ i) limAdm (zeroN i)
        parameterPositive X₀ ph θ selected (originalCycles i)
    have selected:OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uM}
        adm N Qe R P i (D i) (e i) (U i).chart (J₀ i) (U i).time.t (a (some i))
        (B.ch (some i)) 0 (X i) (phase i) (B.angle (some i)):=by
      rw [←j.property]
      exact own i
    exact get (B.ch (some i)) (B.log (some i)) (logs i).2 (logs i).1 (man (some i)) (X i) (phase i) (B.angle (some i)) selected
  choose zHead zAngle zGeoEx using zeroPrepared
  let zGeo(j:Zero):=Classical.choice (zGeoEx j)
  let zMinimum(j:Zero):ℝ:=max 0 (-Real.log (zHead j).d)
  have zeroRim(j:Zero):=c30rTod5_the_same_selected_zero_gravity_measurement_head_bounds_the_whole_true_solved_end_from_one_original_early_reference_rim
    R N Qe B C rooms depth sep j.val (D j.val) (a (some j.val)) (zMinimum j) (man (some j.val))
    G tre₀ (X j.val) (zHead j) (zGeo j) (fun y=>ins j.val 1 y) (ton₀ (some j.val))
  choose zDepth zDeep zBefore zCompact zRead zPay using zeroRim
  let refDepth (i:I):ℝ:=if hz:κ i=0 then zDepth ⟨i,hz⟩ else posDepth ⟨i,lt_of_le_of_ne (kp i).1 (Ne.symm hz)⟩
  let Krim (i:I):Set Q := (B.log (some i)).symm '' ({refDepth i}×ˢ(univ:Set (Y i)))
  have refCompact(i:I):IsCompact (Krim i):=by
    by_cases hz:κ i=0
    · simpa only [Krim,refDepth,dif_pos hz] using zCompact (⟨i,hz⟩:Zero)
    · simpa only [Krim,refDepth,dif_neg hz] using posCompact (⟨i,lt_of_le_of_ne (kp i).1 (Ne.symm hz)⟩:Pos)
  let bigger:=Kstar ∪ Kaf ∪ ⋃i,Krim i
  have biggerCompact:IsCompact bigger:=(KstarCompact.union KafCompact).union (isCompact_iUnion refCompact)
  obtain ⟨m,tr,ma,domains,ann,trace,positive,atOne,n₀,z,zD,KhCompact,bigIn,refIn,refAF,refDepthAF,window,ready⟩:=
    c30rTod2_the_original_cofinal_fills_supply_their_ready_positive_parameter_stages
      R cp adm N Qe qa qb qψ P D e old U J₀ a κ B (fun i=>(kp i).2) logs zeroN X phase own G ins
      (fun i=>(kp i).1) unit k eAF r rp AF rad src rd polar (fun s y=>(out s y).2)
      C rooms depth L p₀ j₀ δ dd.1 dd.2.le gap bigger biggerCompact direction man nonemptyAngles compactAngles owns bandBook
  have sameTrace:tr=tr₀:=by
    funext i y
    exact tendsto_nhds_unique (trace i y) (lim₀ i y)
  subst tr
  let b(n:ℕ)(i:Idx):ℝ:=max (C.start i) (max (B.base i) (m i))+(n:ℝ)+1
  let c(n:ℕ)(i:Idx):ℝ:=b n i+1+Real.log 8+1
  let h:Idx→ℝ:=c n₀
  let q₀:Q:=H.actualOrbitProjection ⟨H.selectedEnd.ι z.val,zD⟩
  let Tcore:=actualReferenceTravelTime N z zD window
  have Tp:0≤Tcore:=add_nonneg (abs_nonneg _) (abs_nonneg _)
  have earlyRefs:∀ᶠn:ℕ in atTop,∀i:I,refDepth i≤b n (some i):=by
    apply Filter.eventually_all.2
    intro i
    simpa only [b,Nat.zero_add] using (tendsto_atTop.mp (c30rTod2_the_literal_old_log_depth_of_the_same_cut_tends_to_top C B m 0 (some i)) (refDepth i))
  obtain ⟨start,after⟩:=eventually_atTop.mp (ready.and earlyRefs)
  let Sg(n:ℕ):ActualPhaseReadyStage N Qe B L δ p₀ j₀ κ G'₀ (b (start+n)) (c (start+n)) h q₀ Tcore:=
    Classical.choice (after (start+n) (Nat.le_add_right start n)).1
  let S'(n:ℕ):C30RTod2ReadyActualPhase N Qe B L δ p₀ j₀ κ G'₀ (b (start+n)) (c (start+n)) h q₀ Tcore:=
    c30rTod2_the_same_produced_phase_is_its_exact_native_measurement_book N Qe B L δ p₀ j₀ κ G'₀ (b (start+n)) (c (start+n)) h q₀ Tcore (Sg n)
  have rimIn(i:I):Krim i⊆c30rTod2ReadyActualPhaseCut B h:=by
    intro q qq
    exact bigIn (Or.inr (mem_iUnion.mpr ⟨i,qq⟩))
  have afIn:Kaf⊆c30rTod2ReadyActualPhaseCut B h:=fun _ hx=>bigIn (Or.inl (Or.inr hx))
  have starIn:Kstar⊆c30rTod2ReadyActualPhaseCut B h:=fun _ hx=>bigIn (Or.inl (Or.inl hx))
  have refEarly(n:ℕ)(i:I):refDepth i≤b (start+n) (some i):=(after (start+n) (Nat.le_add_right start n)).2 i
  have refBefore(n:ℕ)(i:I):refDepth i+Real.log 4<c (start+n) (some i):=by
    have logs:Real.log (4:ℝ)≤Real.log 8:=Real.log_le_log (by norm_num) (by norm_num)
    dsimp only [c]
    linarith only [refEarly n i,logs]
  let cut(n:ℕ):=c30rTod2ReadyActualPhaseCut B (c (start+n))
  let d(n:ℕ):=(S' n).X.radius∘(Subtype.val:cut n→Q)
  let E(n:ℕ):=ActualFillingDouble (d n)
  let chart(n:ℕ):=(S' n).A.closedWrittenDoubleCover.repackNative L
  let base(n:ℕ):E n:=actualFillingDoubleIncl (d n) true ⟨q₀,(S' n).reference⟩
  letI(n:ℕ):ChartedSpace SM (E n):=(chart n).sameChartedSpace (d n)
  letI(n:ℕ):IsManifold CutModel ∞ (E n):=(chart n).sameDoubleIsManifold (d n)
  letI(n:ℕ):CompactSpace (cut n):=isCompact_iff_compactSpace.mp (S' n).X.compactCut
  letI(n:ℕ):ConnectedSpace (cut n):=isConnected_iff_connectedSpace.mp (S' n).X.connectedCut
  letI(n:ℕ):CompactSpace (E n):=actualFillingDouble_compact (d n) (S' n).A.dcont
  letI(n:ℕ):ConnectedSpace (E n):=actualFillingDouble_connected (d n) (S' n).A.dcont (S' n).X.nonemptyRim
  letI(n:ℕ):T2Space (E n):=inferInstance
  letI(n:ℕ):SecondCountableTopology (E n):=inferInstance
  letI(n:ℕ):MeasurableSpace (E n):=borel (E n)
  letI(n:ℕ):BorelSpace (E n):=⟨rfl⟩
  letI(n:ℕ):Nonempty (E n):=⟨base n⟩
  let IsRoot(n:ℕ)(s:ℝ)(u:E n→ᵇℝ):Prop:=C30RTod5ActualNormalizedSharpZero (S' n).F (base n) s u
  have earlyHeights(n:ℕ):=c30rTod2_original_phase_stage_has_its_same_paired_core_heights
    N Qe B L δ p₀ j₀ κ G'₀ (b (start+n)) (c (start+n)) h q₀ Tcore (S' n)
  have he(n:ℕ)(p:E n):ContMDiffOn 𝓘(ℝ,SM) CutModel ∞ ((S' n).A'.chart p).symm ((S' n).A'.chart p).target:=
    (earlyHeights n).1 p
  have earlyBound(n:ℕ)(s:ℝ)(ss:s∈Icc δ (1:ℝ))(u:E n→ᵇℝ)(sol:IsRoot n s u)(x:E n)
      (hx:x.val.2.val∈c30rTod2ReadyActualPhaseCut B h):|u x|≤Tcore:=
    ((earlyHeights n).2.2 s ss u sol).2 x hx
  obtain ⟨Ro,RoBound,afActual⟩:=afPay Tcore Tp
  have RoP:0<Ro:=zero_lt_one.trans_le RoBound
  have afRate(D₀:ℝ)(fD:flo<D₀)(rD:Ro<Real.exp D₀)
      (s:ℕ→ℝ)(u:∀n,E n→ᵇℝ)(ss:∀n,s n∈Icc δ (1:ℝ))(roots:∀n,IsRoot n (s n) (u n)):
      ∀ᶠ n in atTop,∀q∈(B.log none).source,(B.log none q).1=D₀→
        |c30rTod2NativePhysicalComparisonLapseOnActualStage N Qe (S' n).A' (S' n).F (S' n).P (s n) (u n)
          ((S' n).P q)-(1+s n)/2|≤η:=by
    have grew:=c30rTod2_the_literal_old_log_depth_of_the_same_cut_tends_to_top C B m start none
    have later:∀ᶠ n in atTop,Real.log (2*Real.exp D₀)<b (start+n) none:=
      grew.eventually (eventually_gt_atTop _)
    filter_upwards [later] with n hn
    intro q qs read
    have r:= (floPay D₀ fD q qs read).1
    have sq:2*‖k q‖<Real.exp (b (start+n) none):=by
      rw [r,←Real.exp_log (mul_pos (by norm_num:(0:ℝ)<2) (Real.exp_pos D₀))]
      exact Real.exp_lt_exp.mpr hn
    exact afActual L p₀ j₀ κ G'₀ (b (start+n)) (c (start+n)) h q₀ (S' n) afIn (s n) (ss n) (u n) (roots n) q qs (r.symm ▸ rD) sq
  obtain ⟨affWidth,affP,α,αp,affPrice⟩:=innerAffine
  have affine(i:I):∃width>0,∀ρ∈Ioo (0:ℝ) width,∀p∈(B.log (some i)).source,(B.log (some i) p).1= -Real.log ρ→
      ∀s∈Icc (0:ℝ) 1,0<graphActualClockSquare (c30rGSharpFromOriginal N Qe p s) (axisRead 0) (c30rTod5OriginalLiftAt H p p 0):=by
    refine ⟨affWidth,affP,?_⟩
    intro ρ hr p ps pr s ss
    let x:Q:=(B.log (some i)).symm (-Real.log ρ,(B.log (some i) p).2)
    have read:x=p:=by
      dsimp only [x]
      rw [←pr,Prod.mk.eta,(B.log (some i)).left_inv ps]
    have belongs:p∈⋃j:I,Set.range (fun y:Y j=>(B.log (some j)).symm (-Real.log ρ,y)):=
      mem_iUnion.mpr ⟨i,⟨(B.log (some i) p).2,read⟩⟩
    exact αp.trans_le ((affPrice (fun _=>ρ) (fun _=>hr)).2 p belongs p (mem_extChartAt_source p) s ss)
  obtain ⟨cCmp,φCmp,compMap,contains,deepCmp,markCmp,continued⟩:=
    c30rTod2_the_true_original_sphere_prices_close_the_genuine_positive_band_on_any_prescribed_original_compact
      N Qe B L δ η dd.1 dd.2 ηp ηsmall p₀ j₀ κ G'₀ C rooms depth m ann domains h q₀ Tcore start Kstar KstarCompact gap
      S' flo Ro RoP (fun t ts q qs d=>(floPay t ts q qs d).2) he afRate (by
        intro i
        by_cases zi:κ i=0
        · let ix:Zero:=⟨i,zi⟩
          let j:Idx:=some i
          let bz:=zDepth ix
          have br:refDepth i=bz:=dif_pos zi
          have b0p:0≤bz:=
            ((le_max_left _ _).trans (le_max_left _ _)).trans (zDeep ix).le
          have lz:a j≤bz:=((le_max_left _ _).trans (le_max_right _ _)).trans (zDeep ix).le
          have dz:Real.exp (-bz)≤(zHead ix).d:=by
            have a':-Real.log (zHead ix).d<bz:=
              ((le_max_right _ _).trans (le_max_left _ _)).trans_lt (zDeep ix)
            rw [←Real.exp_log (zHead ix).dp]
            exact Real.exp_le_exp.mpr (by linarith only [a'])
          have buffers:=c30rTod2_the_same_physical_fixed_extreme_buffer_is_retained_eventually_for_every_existing_root
            B.log sep i (B.base j) bz (B.target j) E (fun n=>(S' n).P) (fun n=>b (start+n))
            (c30rTod2_the_literal_old_log_depth_of_the_same_cut_tends_to_top C B m start j) (fun n=>(S' n).source)
          have heights(n:ℕ)(s:ℝ)(ss:s∈Icc δ (1:ℝ))(u:E n→ᵇℝ)(root:IsRoot n s u)
              (l:ℝ)(lb:bz≤l)(y:Y i)(ly:(l,y)∈(B.log j).target)
              (pP:(B.log j).symm (l,y)∈(S' n).P.source):
              |u ((S' n).P ((B.log j).symm (l,y)))|≤Tcore+17*(Real.exp (-l))^(-(1/2:ℝ)):=by
            let S:=S' n
            let q:Q:=(B.log j).symm (l,y)
            have qE:q∈(B.log j).source:=(B.log j).map_target ly
            have dep:(B.log j q).1=l:=congrArg Prod.fst ((B.log j).right_inv ly)
            have kind:S.cap.kind j=.degenerate:=(S.capRates j).1.trans (if_pos zi)
            have tim:S.cap.timeUnits j=1:=(S.capRates j).2.2.2.2
            have sca:S.cap.scale j=4*Real.exp (-c (start+n) j):=(S.capRates j).2.2.1
            have gapRead:S.cap.gapUnits j=(c30rTod5PhysicalDepthGap false (c (start+n) j) (b (start+n) j))⁻¹:=(S.capRates j).2.2.2.1
            have slo:S.R.lo j=S.cap.gapUnits j*(4*Real.exp (-c (start+n) j))/4:=by
              calc
                _=(c30rTod5PhysicalDepthGap false (c (start+n) j) (b (start+n) j))⁻¹ *
                     ((4*Real.exp (-c (start+n) j))/4):=(S.scales j).1
                _=S.cap.gapUnits j*((4*Real.exp (-c (start+n) j))/4):=
                    congrArg (fun g:ℝ=>g*((4*Real.exp (-c (start+n) j))/4)) gapRead.symm
                _=_:=by ring
            have shi:S.R.hi j=3*S.cap.gapUnits j*(4*Real.exp (-c (start+n) j))/4:=by
              calc
                _=(c30rTod5PhysicalDepthGap false (c (start+n) j) (b (start+n) j))⁻¹ *
                    (3*(4*Real.exp (-c (start+n) j))/4):=(S.scales j).2.1
                _=S.cap.gapUnits j*(3*(4*Real.exp (-c (start+n) j))/4):=
                    congrArg (fun g:ℝ=>g*(3*(4*Real.exp (-c (start+n) j))/4)) gapRead.symm
                _=_:=by ring
            have oldGap(t:ℝ):S.φ j t=S.cap.gapUnits j*(Real.exp (-t)-Real.exp (-c (start+n) j)):=S.gapRead j t
            have newGap(t:ℝ):S.plog j t=S.cap.gapUnits j*(Real.exp (-t)-Real.exp (-c (start+n) j)):=
              ((S.radial j).2.2.2.2.2 t).trans (oldGap t)
            have hold:(B.log j).symm '' ({bz}×ˢ(univ:Set (Y i)))⊆c30rTod2ReadyActualPhaseCut B h:=by
              simpa only [Krim,br] using rimIn i
            have late:bz+Real.log 4<c (start+n) j:=br ▸ refBefore n i
            have earlier:bz≤b (start+n) j:=br ▸ refEarly n i
            have paid:=zPay ix (c (start+n)) (b (start+n)) S.plog S.φ S.X L S.A S.R (Icc δ (1:ℝ)) S.cap S.W
              ⟨dd.2.le,le_rfl⟩ late earlier S.sourceRead S.entryRead S.targetRead (S.sides j) S.label oldGap
              (S.radial j).2.2.2.2.1 newGap S.installed kind tim sca slo shi S.capFields
              s ss ⟨dd.1.le.trans ss.1,ss.2⟩ p₀ j₀ S.A' S.F (base n) u root (he n) S.j S.frameTag (S.readAll s ss) Tcore
            have rimBound:∀x:E n,x.val.2.val∈(B.log j).source ∧ bz≤(B.log j x.val.2.val).1→
                (B.log j x.val.2.val).1=bz→|u x|≤Tcore:=
              fun x hx hd=>earlyBound n s ss u root x (hold (zRead ix _ hx.1 hd))
            have paidQ:((S.P q).val.2.val)=q:=by rw [(S.incl q pP).1];rfl
            have posPoint:(S.P q).val.2.val∈(B.log j).source ∧ bz≤(B.log j (S.P q).val.2.val).1:=by
              rw [paidQ,dep];exact ⟨qE,lb⟩
            have physicalDepth:(B.log (some ix.val) (S.P q).val.2.val).1=l:=by
              change (B.log j (S.P q).val.2.val).1=l
              rw [paidQ,dep]
            have paidHere:=paid rimBound (S.P q) posPoint
            rw [physicalDepth] at paidHere
            exact paidHere
          letI : ChartedSpace Ω (Ang j):=B.ch j
          letI : IsManifold I₂ ∞ (Ang j):=man j
          letI : CompactSpace (Ang j):=inferInstanceAs (CompactSpace (Y i))
          letI : PreconnectedSpace (Ang j):=inferInstanceAs (PreconnectedSpace (Y i))
          letI : Nonempty (Ang j):=inferInstanceAs (Nonempty (Y i))
          letI:IsManifold I₂ ∞ (Y i):=man j
          obtain ⟨w,wp,paid⟩:=
            c30rTod2_every_actual_root_of_the_same_fixed_band_pays_the_whole_degenerate_native_sphere_at_one_late_cutoff
              N Qe E (fun n=>(S' n).A') (fun n=>(S' n).F) (fun n=>(S' n).P) δ dd.1.le base he (fun n=>(S' n).lor)
              (fun n s ss p hp q hq ex=>let v:=(S' n).reg p hp q hq ex;⟨v.1,v.2.1,v.2.2 s ss⟩)
              gap T tRead (B.log j) (D i).P (B.base j) bz (a j) lz b0p (zHead ix) dz (B.target j) (B.invSmooth j)
              Tcore Tp heights buffers η ηp
          refine ⟨w,wp,?_⟩
          intro ρ hr
          obtain ⟨M,Mp,hpaid⟩:=paid ρ hr
          refine ⟨M,Mp,?_⟩
          intro he' ss u sb roots
          filter_upwards [hpaid] with n bought
          intro q qs tq
          obtain ⟨_,lap,ang,_⟩:=bought (ss n) (sb n) (u n) (roots n) q qs tq
          exact ⟨lap,fun z=>ang z⟩
        · have ki:0<κ i:=lt_of_le_of_ne (kp i).1 (Ne.symm zi)
          let ix:Pos:=⟨i,ki⟩
          let j:Idx:=some i
          let bz:=posDepth ix
          have br:refDepth i=bz:=dif_neg zi
          let B0:=Tcore+5*(Real.exp (-bz))^(1/2:ℝ)
          have B0p:0≤B0:=add_nonneg Tp (mul_nonneg (by norm_num) (Real.rpow_nonneg (Real.exp_pos _).le _))
          have height(n:ℕ)(s:ℝ)(ss:s∈Icc δ (1:ℝ))(u:E n→ᵇℝ)(root:IsRoot n s u):
              ∀x:E n,x.val.2.val∈(B.log j).source ∧ bz≤(B.log j x.val.2.val).1→|u x|≤B0:=by
            have before:bz+Real.log 4<c (start+n) j:=by
              rw [←br]
              exact refBefore n i
            have early:bz≤b (start+n) j:=by
              rw [←br]
              exact refEarly n i
            exact posPay ix L δ dd.2.le dd.1.le p₀ j₀ (b (start+n)) (c (start+n)) h q₀ Tcore (S' n)
              (by simpa only [Krim,br] using rimIn i) before early s ss u root
          obtain ⟨Z,top,mark,θ,Xw,near,σ,μ,ν,signal,sig,μp,νp,μν,good,actRead,receipt⟩:=(pos₀ i ki).2
          letI:TopologicalSpace Z:=top
          have full:(mark '' (univ:Set (Y i)))=(univ:Set Z):=Set.image_univ_of_surjective mark.surjective
          letI:CompactSpace Z:=⟨by rw [←full];exact isCompact_univ.image mark.continuous⟩
          let moved:=c30rTod6NativeFiniteClockPhase (phase i).action (phase i).ang σ
          have grows:=c30rTod2_the_literal_old_log_depth_of_the_same_cut_tends_to_top C B m start j
          let comparisonReceipt (fo:Fintype Idx):Prop:=
            letI:=fo
            C30RTod6TheTrueWholePositiveRimMeasuresItsOwnActualRegisteredNativeRootAndMaterialClockOnACommonFiniteCover
              (Sigma Ang) N Qe B.log j mark θ Xw near moved (κ i) μ ν B0 bz σ (fun n=>b (start+n) j)
          have originalReceipt:comparisonReceipt (c30rTod2TheDefaultFiniteOptionalEndRoster (I:=I)):=
            receipt B0 bz B0p (fun n=>b (start+n) j) grows
          have fo:c30rTod2TheDefaultFiniteOptionalEndRoster (I:=I)=Fintype.ofFinite Idx:=Subsingleton.elim _ _
          have exactReceipt:comparisonReceipt (Fintype.ofFinite Idx):=(congrArg comparisonReceipt fo) ▸ originalReceipt
          have registered:=c30rTod6_every_registered_positive_gravity_cap_in_the_same_sharp_filling_has_its_own_fixed_sphere_lapse_book_on_the_actual_native_rotation_clock_before_solving_any_of_its_compact_equations
            R adm N Qe qa qb qψ P i (D i) (e i) (U i) (J₀ i) (a j) (κ i) ki (kp i).2 B (logs i).1 (logs i).2.symm
            (zeroN i) (strong i) (fun q=>gap _ (N.product (0,q)).property) (X i) (phase i) (own i)
          have priced:=c30rTod2_the_genuine_positive_physical_circle_pays_both_observations_on_its_same_fixed_band_phase_stages
            N Qe B L δ dd.1.le p₀ j₀ κ G'₀ (fun n=>b (start+n)) (fun n=>c (start+n)) h q₀ Tcore S'
            i ki (a j) bz B0 η B0p ηp gap sep grows mark θ Xw near good moved μ ν σ sig
            exactReceipt (affine i) (man j) (X i) (phase i)
            (owns i).1 (D i).P registered height
          obtain ⟨w,wp,paid⟩:=priced
          refine ⟨w,wp,?_⟩
          intro ρ hr
          obtain ⟨M,Mp,atR⟩:=paid ρ hr
          refine ⟨M,Mp,?_⟩
          intro he' ss u sb roots
          filter_upwards [atR he' ss u sb roots] with n got
          intro q qs tq
          exact ⟨(got q qs tq).1,fun _=>(got q qs tq).2⟩)
  refine ⟨m,tr₀,cCmp,φCmp,compMap,contains,deepCmp,trace,markCmp,ann,h,q₀,Tcore,Tp,?_⟩
  intro nmin
  obtain ⟨next,valid⟩:=eventually_atTop.mp continued
  let n:=max nmin next
  refine ⟨start+n,(le_max_left _ _).trans (Nat.le_add_left n start),?_⟩
  -- Keep the entire stage and its dependent continuation proof together.
  -- The target field is inferred from the public contract, not re-elaborated.
  let post (g:C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang):Prop:=
    ∃S:C30RTod2ReadyActualPhase N Qe B L δ p₀ j₀ κ g (b (start+n)) (c (start+n)) h q₀ Tcore,
      let K:=c30rTod2ReadyActualPhaseCut B (c (start+n))
      let d:=S.X.radius∘(Subtype.val:K→Q)
      let Cn:=S.A.closedWrittenDoubleCover.repackNative L
      let x₀:=actualFillingDoubleIncl d true ⟨q₀,S.reference⟩
      letI:=Cn.sameChartedSpace d
      letI:=Cn.sameDoubleIsManifold d
      (∀i,cCmp i<b (start+n) i) ∧ c30rTod2ReadyActualPhaseCut B cCmp⊆S.P.source ∧
      ∀r∈Icc δ (1:ℝ),∃u,C30RTod5ActualNormalizedSharpZero S.F x₀ r u ∧
        ∀x∈S.P '' c30rTod2ReadyActualPhaseCut B cCmp,0<c30rTod5NativeSharpContactGap S.F
          (fun s x=>c30rTod2OriginalStationaryComparisonL N Qe s (S.P.symm x)) r u x
  have physicalPost:post G'₀:=⟨S' n,valid n (le_max_right _ _)⟩
  have expressInPublicField
      (g:C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang)
      (same:g=G'₀):post g:=(congrArg post same).mpr physicalPost
  refine expressInPublicField _ ?_
  symm
  refine congrArg (fun t:∀j:Idx,Ang j→ℝ×ℝ×ℝ=>
    c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook G (fun j:Idx=>j.isSome) t) ?_
  funext j
  cases j <;> rfl

/-- Original exterior, original physical fields and canonical unit clock.
The fixed positive sharp continuation is now obtained on actual original
cofinal doubles, including any prescribed exterior compact before roots. -/
theorem c30rTod2_the_bare_original_exterior_and_its_same_true_ADM_unit_clock_pay_the_full_positive_parameter_continuation
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel)(τ:ℝ) :
    ∃(Q₀:ActualNormalizedErnstPotentials H)(D:RestActualOriginalPhysicalEndReceipt H τ),
      D.orientation=Q₀.o ∧ D.electric=Q₀.a ∧ D.magnetic=Q₀.b ∧ D.twist=Q₀.ψ ∧
      let H' := knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)
      H'.g=H.g ∧ H'.F=H.F ∧ H'.T=(fun x=>D.a⁻¹ • H.T x) ∧
      H'.selectedEnd.ι=H.selectedEnd.ι ∧ H'.cut.inclusion=H.cut.inclusion ∧ H'.endCount=H.endCount ∧ H'.outside=H.outside ∧
      NormalizesAtEnd H' 1 ∧
      (∀τ' (D':RestActualOriginalPhysicalEndReceipt H' τ'),D'.a=1) ∧
      C30RTod2TheActualUnitExteriorKeepsItsSameOldSolutionAndContinuesEveryPhysicalPositiveBand H'
        (show H'.OriginalMarkedCofinalCore from core) (show H'.FarLabel from z₀) τ:=by
  obtain ⟨Q₀,D,oe,ea,eb,et,gg,ff,tt,ι,cut,cnt,doc,normal,every,old⟩:=
    c30rTod2_the_bare_physical_exterior_carries_its_real_unit_old_book_and_every_positive_filling_band_on_its_one_actual_angular_manifold H core z₀ τ
  let H':=knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)
  let C':H'.OriginalMarkedCofinalCore:=core
  let z':H'.FarLabel:=z₀
  exact ⟨Q₀,D,oe,ea,eb,et,gg,ff,tt,ι,cut,cnt,doc,normal,every,
    c30rTod2_the_same_unit_solved_book_itself_continues_every_positive_parameter_over_each_preassigned_original_compact H' C' z' τ old⟩



/-- The compact part and finite closed AF tails of the original cut, in
the form of manuscript assumption (iii), supply the core. The far base
point is picked on the same selected end. -/
theorem c30rTod2_the_original_closed_AF_decomposition_itself_supplies_every_physical_positive_band
    (H:ClassificationInput (M:=M) (S:=S))(closedAF:H.HasOneOriginalClosedPhysicalAFDecomposition)(τ:ℝ) :
    let core:=(H.the_same_compact_part_and_original_closed_AF_charts_are_equivalent_to_the_original_cofinal_compact_core).mp closedAF
    ∃(z₀:H.FarLabel)(Q₀:ActualNormalizedErnstPotentials H)(D:RestActualOriginalPhysicalEndReceipt H τ),
      D.orientation=Q₀.o ∧ D.electric=Q₀.a ∧ D.magnetic=Q₀.b ∧ D.twist=Q₀.ψ ∧
      let H' := knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)
      H'.g=H.g ∧ H'.F=H.F ∧ H'.T=(fun x=>D.a⁻¹ • H.T x) ∧
      H'.selectedEnd.ι=H.selectedEnd.ι ∧ H'.cut.inclusion=H.cut.inclusion ∧ H'.endCount=H.endCount ∧ H'.outside=H.outside ∧
      NormalizesAtEnd H' 1 ∧
      (∀τ' (D':RestActualOriginalPhysicalEndReceipt H' τ'),D'.a=1) ∧
      C30RTod2TheActualUnitExteriorKeepsItsSameOldSolutionAndContinuesEveryPhysicalPositiveBand H'
        (show H'.OriginalMarkedCofinalCore from core) (show H'.FarLabel from z₀) τ:=by
  intro core
  obtain ⟨x,hx⟩:=NormedSpace.exists_lt_norm ℝ SpaceModel H.R
  exact ⟨⟨x,hx⟩,c30rTod2_the_bare_original_exterior_and_its_same_true_ADM_unit_clock_pay_the_full_positive_parameter_continuation H core ⟨x,hx⟩ τ⟩

end

end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_the_same_unit_solved_book_itself_continues_every_positive_parameter_over_each_preassigned_original_compact
#print axioms EMClassification.Tod4.c30rTod2_the_bare_original_exterior_and_its_same_true_ADM_unit_clock_pay_the_full_positive_parameter_continuation
#print axioms EMClassification.Tod4.c30rTod2_the_original_closed_AF_decomposition_itself_supplies_every_physical_positive_band
