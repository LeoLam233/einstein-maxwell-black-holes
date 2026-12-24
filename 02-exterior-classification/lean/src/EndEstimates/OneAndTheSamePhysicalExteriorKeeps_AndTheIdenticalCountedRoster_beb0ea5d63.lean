import C30RTod6TheOriginalPhysicalExteriorAndItsOwnPositiveFillingBandsProduceOneUncutPositiveMaximalHorizontalSectionWithAllItsInnerLapseTraces
import C30RTod6TheSameOldJacobiSectionInTheOriginalUnitBookHasEveryTrueSubcriticalHeightPowerAlongItsOwnActualCofinalSolutionsR3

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



def C30RTod6TheseTwoNativeSectionsKeepTheirOneCommonOriginalRimRosterAndBothActualSolutionFamilies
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
    (q₀:C30RBase H)(wOld w:C30RBase H→ℝ):Prop:=
    let Q:=C30RBase H
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
    let I:=edgeComponents R.sectionSet
    let Y(i:I):=↥i.val
    let Idx:=Option I
    let Ang:=C30RTod5SharpRimAngle Y
    let Nov:=C30RTod5SharpRimVectorModel (I:=I)
    ∃ fin:Finite I,
      letI:Finite I:=fin
      letI:Fintype I:=Fintype.ofFinite I
      letI:Fintype Idx:=Fintype.ofFinite Idx
      ∃cp:∀i:I,CompactSpace (Y i),
      letI(i:I):CompactSpace (Y i):=cp i
      ∃(C:ActualGraphNativeLogClockCollars Q Idx)
        (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)(T:M→ℝ)
        (a:Idx→ℝ)(L:(ℝ×(ℝ×ℝ))≃L[ℝ]SpaceModel)(κ:I→ℝ)(p₀:Bool×Q)(j₀:Sigma Ang),
        (∀i:I,B.log (some i)=(U i).chart ∧ B.ch (some i)=(U i).charted) ∧
        (∀i,(C.room i:Set Q)=(B.log i).source) ∧
        (∀i,C.depth i=fun q=>(B.log i q).1) ∧
        (B.log none).source=eAF.source ∧ (∀q,B.log none q=((eAF q).1,ULift.up (eAF q).2)) ∧
        ContMDiffOn STModel RModel ∞ T H.outside ∧
        (∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p)) ∧
        (∀i s,s>a (some i)→∀y,(N.product (0,(U i).chart.symm (s,y))).val=J₀ i s y) ∧
        (letI:=B.ch;∀i:Idx,IsManifold 𝓘(ℝ,Nov i) ∞ (Ang i)) ∧
        (∀i,0≤κ i ∧ (U i).cut≤a (some i)) ∧
        C30RTod5AllActualCofinalFillingDomainsAndTheirLiteralSignedSwitchScales C B a L ∧
        letI : ∀ i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
        letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Ang none):=B.ch none
        letI (i:I):ChartedSpace (ℝ×ℝ) (Y i):=B.ch (some i)
        ∃ mc:∀i:I,IsManifold I₂ ∞ (Y i),
        letI(i:I):IsManifold I₂ ∞ (Y i):=mc i
        ∃ (X:∀i:I,C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))
          (phase:∀i:I,C30RTod5ActualCommonCapAngularPhase (X i))
          (G:C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang)
          (tr:∀i:I,Y i→ℝ×ℝ×ℝ),
        (∀i,OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uM}
          adm N Qe R P i (D i) (e i) (U i).chart (J₀ i) (U i).time.t (a (some i))
          (B.ch (some i)) (κ i) (X i) (phase i) (B.angle (some i))) ∧
        (∀i:I,∀s y,G.Γ (some i) s y=(X i).Γ y ∧ G.γ (some i) s y=(X i).γ y ∧
          G.Yfield (some i) s y=(X i).Y y ∧ G.Wfield (some i) s y=(X i).W y) ∧
        (∀i y,Tendsto (fun s:ℝ=>let p:=J₀ i s y;(Qe.a p,Qe.b p,Qe.ψ p)) atTop (𝓝 (tr i y))) ∧
        let tre:∀j:Idx,Ang j→ℝ×ℝ×ℝ:=fun j=>Option.casesOn (motive:=fun k:Idx=>Ang k→ℝ×ℝ×ℝ) j (fun _=>0) tr
        let G':=c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook G (fun j:Idx=>j.isSome) tre
        (∀i y,G'.Γ i 1 y=G.Γ i 1 y ∧ G'.γ i 1 y=G.γ i 1 y ∧ G'.Yfield i 1 y=G.Yfield i 1 y ∧ G'.Wfield i 1 y=G.Wfield i 1 y) ∧
        (∀j:{i:I//κ i=0},∃head:C30RTod5OneActualZeroGravityFixedAlphaMeasurementBase (C:=Y j.val) N Qe (B.log (some j.val)) (D j.val).P (a (some j.val)),
          B.angle (some j.val)=(show Y j.val→OpenPartialHomeomorph (Y j.val) Ω from chartAt Ω) ∧ Nonempty (C30RTod6OneRealFixedAlphaHeadOwnsEverySubcriticalExtremePower N Qe R j.val (D j.val)
            (B.log (some j.val)) (a (some j.val)) head (X j.val) (tr j.val))) ∧
        (∀i:I,κ i=0→∀β∈Ioo (0:ℝ) 1,∃s₀ A₀:ℝ,a (some i)<s₀ ∧ 0≤A₀ ∧
          ∀q∈(U i).chart.source,s₀≤((U i).chart q).1→|wOld q|≤A₀+(1+32*β)*(Real.exp (-((U i).chart q).1))^(-β)) ∧
        ∃(s:ℕ→ℝ)(b c early:ℕ→Idx→ℝ)(orig:ℕ→Q)(dur:ℕ→ℝ),
          (∀n,s n∈Ioo (0:ℝ) 1) ∧ Tendsto s atTop (𝓝 0) ∧ (∀i,Tendsto (fun n=>b n i) atTop atTop) ∧
          ∃st:∀n,C30RTod2ReadyActualPhase N Qe B L (s n) p₀ j₀ κ G' (b n) (c n) (early n) (orig n) (dur n),
          let K(n:ℕ):Set Q:=c30rTod2ReadyActualPhaseCut B (c n)
          let d:=fun n=>(st n).X.radius ∘ (Subtype.val:K n→Q)
          let E(n:ℕ):=ActualFillingDouble (d n)
          let ch(n:ℕ):=(st n).A.closedWrittenDoubleCover.repackNative L
          letI(n:ℕ):ChartedSpace SpaceModel (E n):=(ch n).sameChartedSpace (d n)
          letI(n:ℕ):IsManifold CutModel ∞ (E n):=(ch n).sameDoubleIsManifold (d n)
          let A:∀n,ActualSpatialMetricAtlas (E n):=fun n=>(st n).A'
          let F:∀n,C30RTod5ActualSameFillingSharpFamily (A n):=fun n=>(st n).F
          let pin:∀n,OpenPartialHomeomorph Q (E n):=fun n=>(st n).P
          ∃(u:∀n,E n→ᵇℝ)(seq:ℕ→ℕ),StrictMono seq ∧
            (∀n,C30RTod5ActualNormalizedSharpZero (F n) (pin n q₀) (s n) (u n)) ∧
            (∀K:Set Q,IsCompact K→∃a₀:ℝ,∀ᶠ n in atTop,∀p∈K,p∈(pin n).source ∧ |u n (pin n p)|≤a₀) ∧
            let jet:=fun (p:Q)(v:Q→ℝ)=>actualGraphFullJetDisplay (c30rNativeHeight H v p) (c30rModelCenter H p)
            ∀p,Tendsto (fun n=>u (seq n) (pin (seq n) p)) atTop (𝓝 (w p)) ∧
              Tendsto (fun n=>jet p (fun x=>u (seq n) (pin (seq n) x))) atTop (𝓝 (jet p w)) ∧
              Tendsto (fun n=>(c30rTod2OriginalStationaryComparisonL N Qe (s (seq n)) ((pin (seq n)).symm (pin (seq n) p)))^(1/3:ℝ)/
                Real.sqrt (actualFillingCenteredNativePressure (A (seq n)) ((F (seq n)).nativeSharp (s (seq n))) 0 (pin (seq n) p) (u (seq n)∘((A (seq n)).chart (pin (seq n) p)).symm)))
                atTop (𝓝 (c30rTod6UncutZeroUnitBaseKillingLapse N Qe p (c30rNativeHeight H w p)))

def C30RTod6OriginalUnitAndUncutHorizontalSectionsRetainTheirFullNativeDataAndEveryOriginalJacobiHeightPower
    (H:ClassificationInput (M:=M) (S:=S))(τ:ℝ):Prop:=
    let Q:=C30RBase H
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
    letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
    ∃ (Qe:ActualNormalizedErnstPotentials H)(adm N:RestActualOriginalPhysicalEndReceipt H τ)
      (R:OriginalC30RSignedDegreeSection H),
      adm.orientation=Qe.o ∧ adm.electric=Qe.a ∧ adm.magnetic=Qe.b ∧ adm.twist=Qe.ψ ∧
      (∃k:NNReal,k<1 ∧ LipschitzWith k (normOriginalRestHarmonicSpatialDisplacement adm.u)) ∧
      normOriginalRestHarmonicSpatialDisplacement adm.u 0=0 ∧
      N.a=1 ∧ N.a=adm.a ∧ N.m=adm.m ∧ N.electric=adm.electric ∧ N.magnetic=adm.magnetic ∧
      N.twist=adm.twist ∧ (∀p,N.A.inverseChart p=adm.A.inverseChart p) ∧
      let I:=edgeComponents R.sectionSet
      let Y(i:I):=↥i.val
      let V:=Option I
      ∃ (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(D:∀i:I,PhysicalReferenceForOneOriginalMark R i)
        (old:ActualGraphNativeLogClockCollars Q V)(e:∀i:I,OpenPartialHomeomorph Q (ℝ×Y i))
        (U:∀i:I,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=Y i) old (some i))
        (J₀:∀i:I,ℝ→Y i→M)(k:OpenPartialHomeomorph Q SpaceModel)
        (kAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(r:ℝ)(q₀:Q)
        (w₁:Q→ℝ)(σ₁:Q→H.actualOutsideOpen)(K:RestMassActualOneGraphNativeADMBook H τ N w₁ k)
        (w:Q→ℝ)(σ:Q→H.actualOutsideOpen),
        C30RTod2LiteralRawCollarsOnTheirActualClockRoster R D old e ∧
        (∀i,OriginalCountedTerminalFieldsReadOnThisGlobalClocksActualLocalTimeAndZeroSection R P i (D i) (e i) (U i).time.t (J₀ i)) ∧
        0<r ∧ C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k kAF r ∧
        (∀p∈kAF.source,(kAF p).1=Real.log ‖k p‖ ∧ (kAF p).2.val=‖k p‖⁻¹ • k p) ∧
        ContMDiff CutModel RModel ∞ w₁ ∧ w₁ q₀=0 ∧ ContMDiff CutModel STModel ∞ σ₁ ∧
        (∀p,σ₁ p=N.product (w₁ p,p) ∧ H.actualOrbitProjection (σ₁ p)=p ∧
          c30rTod5CofinalNativeMaximalAt N Qe 1 p (c30rNativeHeight H w₁ p)) ∧
        (∀p,
                let v:=c30rNativeHeight H w₁ p
                let y:=c30rModelCenter H p
                let G:=c30rSourceMetric N p
                let z:=c30rHeightPoint v y
                let m:=(σ₁ p).val
                let N₀:=(Real.sqrt (stationaryGraphPressure G (c30rHeightSlope v) z))⁻¹
                let n:=mfderiv STModel STModel (c30rSourceRoom N p) z (stationaryGraphNormalCoord G (c30rHeightSlope v) z)
                H.g m n n= -1 ∧
                (∀e:SpaceModel,H.g m n (mfderiv CutModel STModel (c30rLocalGraphInSpacetime N p v) y e)=0) ∧
                -H.g m n (H.T m)=N₀ ∧ 0<N₀) ∧
        K.hasNativeWindows ∧ (∀i,∀η>0,∃b:ℝ,∀p∈(U i).chart.source,b<((U i).chart p).1→|K.N p|<η) ∧
        0<N.sameADMMass ∧ Nonempty I ∧ (∀p,0<K.N p ∧ K.N p<1) ∧ (∀x∈H.outside,c30rOriginalF H x<1) ∧
        ContMDiff CutModel RModel ∞ w ∧ w q₀=0 ∧ ContMDiff CutModel STModel ∞ σ ∧
        (∀p,σ p=N.product (w p,p) ∧ H.actualOrbitProjection (σ p)=p ∧
          c30rZeroPhysicalGraphLaw N Qe p (c30rNativeHeight H w p) ∧
          c30rZeroMeasuredSectionAt N Qe p (c30rNativeHeight H w p) ∧
          c30rZeroIntrinsicGeometryAt N Qe p (c30rNativeHeight H w p)) ∧
        (∀i,∀η>0,∃b:ℝ,∀p∈(U i).chart.source,b≤((U i).chart p).1→
          let a:=c30rPhysicalReadout N Qe 0 w p
          |c30rScaledPhysicalLapse 0 a.2.1 a.2.2|<η) ∧
        C30RTod6TheseTwoNativeSectionsKeepTheirOneCommonOriginalRimRosterAndBothActualSolutionFamilies H N adm Qe R P D old e U J₀ kAF q₀ w₁ w

set_option maxRecDepth 16384 in
theorem c30rTod6_the_same_original_unit_Jacobi_section_and_final_uncut_horizontal_section_retain_every_old_extreme_height_power_with_their_shared_true_parameter_roster
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel)(τ:ℝ)
    (book:C30RTod2TheActualUnitExteriorKeepsItsSameOldSolutionAndContinuesEveryPhysicalPositiveBand H core z₀ τ):
    C30RTod6OriginalUnitAndUncutHorizontalSectionsRetainTheirFullNativeDataAndEveryOriginalJacobiHeightPower H τ:=by
  classical
  let Q:=OrbitSpace H.flow H.outside
  letI:ChartedSpace SM Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  letI:T2Space Q:=H.actualOutsideOrbitT2
  letI:SecondCountableTopology Q:=H.actualOutsideOrbitSecondCountable
  letI:Fact (Module.finrank ℝ SM=2+1):=⟨finrank_euclideanSpace_fin⟩
  obtain ⟨Qe,adm,R,oe,ae,be,te,lip,origin,fin,P,D,old,e,U,J₀,C,N,T,eAF,k,r,B,a,L,κ,p₀,j₀,
    raw,unit,phys,strong,tS,tRead,tf,rp,AF,rad,na,nm,ne,nb,nt,ni,src,rd,logs,zeroN,innerGerm,rooms,depth,late,man,dom,
    X,phase,G,kp,owns,cancel,own,ins,out,polar,filled,continueBand,solved⟩:=book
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
  obtain ⟨hold,z,zD,earlyOld,Kold,baseOld,calm,mOld,fOld,solOld,normOld,compactOld,farOld,heightOld,subOld,wOld,σOld,incrOld,smOld,wOldZero,σOldS,graphsOld,geomOld,K,tag,traceOld,mass,inh,boundOld,deform⟩:=solved
  let q₀:=H.actualOrbitProjection ⟨H.selectedEnd.ι z.val,zD⟩
  have gap(x:M)(hx:x∈H.outside):c30rOriginalF H x<1:=(deform x hx).1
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
  obtain ⟨m₀,tr₀,ma₀,dom₀,ann₀,lim₀,pos₀,ton₀,_⟩:=filled 1 zero_lt_one le_rfl
  let tre₀:∀j:Idx,Ang j→ℝ×ℝ×ℝ:=fun j=>Option.casesOn (motive:=fun k:Idx=>Ang k→ℝ×ℝ×ℝ) j (fun _=>0) tr₀
  let G'₀:=c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook G (fun j:Idx=>j.isSome) tre₀
  let Zero:Type _:={i:I//κ i=0}
  -- The zero-gravity head and its independently fixed earlier barrier rim
  -- are supplied here, before choosing any stage or graph.
  have parameterPositive(s:ℝ)(ss:s∈Icc (0:ℝ) 1)(x:M)(hx:x∈H.outside):
      0<sharpQ (c30rSourceLambda s) (c30rOriginalF H x) ∧ 0<c30rSharpFactor Qe s x:=
    ⟨(sharp_parameters_positive _ _ (c30rLambda_price s ss).1 (c30rLambda_price s ss).2 (gap x hx)).1,
      (c30rGlobalSharpPrices Qe s ss x (gap x hx)).1⟩
  have zeroPrepared(j:Zero):
      ∃head:C30RTod5OneActualZeroGravityFixedAlphaMeasurementBase (C:=Y j.val) N Qe (B.log (some j.val)) (D j.val).P (a (some j.val)),
        (B.angle (some j.val))=(show Y j.val→OpenPartialHomeomorph (Y j.val) Ω from chartAt Ω) ∧
        Nonempty (C30RTod6OneRealFixedAlphaHeadOwnsEverySubcriticalExtremePower N Qe R j.val (D j.val) (B.log (some j.val))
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
          Nonempty (C30RTod6OneRealFixedAlphaHeadOwnsEverySubcriticalExtremePower N Qe R i (D i) E (a (some i)) head X₀ (tr₀ i)):=by
      intro χ E eqχ eqE
      subst χ
      subst E
      intro m X₀ ph θ selected
      exact c30rTod6_the_one_actual_zero_gravity_measurement_head_keeps_its_own_gaussian_and_all_prescribed_signed_powers_before_any_late_filling_or_graph_is_fixed
        adm N Qe ae be te ne nb nt R P i (D i) old (U i) (e i) (J₀ i) (a (some i)) (tr₀ i) limAdm (zeroN i)
        parameterPositive X₀ ph θ selected (originalCycles i)
    have selected:OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uM}
        adm N Qe R P i (D i) (e i) (U i).chart (J₀ i) (U i).time.t (a (some i))
        (B.ch (some i)) 0 (X i) (phase i) (B.angle (some i)):=by
      rw [←j.property]
      exact own i
    exact get (B.ch (some i)) (B.log (some i)) (logs i).2 (logs i).1 (man (some i)) (X i) (phase i) (B.angle (some i)) selected
  choose zHead zAngle zGeoEx using zeroPrepared
  let zAllGeo(j:Zero):=Classical.choice (zGeoEx j)
  let zGeo(j:Zero):=(zAllGeo j).toC30RTod5SameFixedAlphaHeadOwnsItsExtremePowerGeometry
  have unitHeights:∀i:I,κ i=0→∀β∈Ioo (0:ℝ) 1,∃s₀ A₀:ℝ,a (some i)<s₀ ∧ 0≤A₀ ∧
         ∀q∈(U i).chart.source,s₀≤((U i).chart q).1→|wOld q|≤A₀+(1+32*β)*(Real.exp (-((U i).chart q).1))^(-β):=by
    intro i zi β hβ
    let zi₀:Zero:=⟨i,zi⟩
    obtain ⟨s₀,A₀,sa,nonneg,_pre,price⟩:=
      c30rTod6_each_original_old_maximal_height_and_its_same_uncut_limit_own_every_subcritical_extreme_power
         (R₀:=R) N Qe C B a L κ p₀ j₀ q₀ calm mOld fOld subOld wOld incrOld
         (fun p=>(graphsOld p).2.2.1) i zi (D i) (man (some i)) X G tre₀ (zHead zi₀)
         (zAllGeo zi₀) rooms depth sep cancel ins solOld compactOld β hβ
    refine ⟨s₀,A₀,sa,nonneg,?_⟩
    simpa only [(logs i).1] using price
  let zMinimum(j:Zero):ℝ:=max 0 (-Real.log (zHead j).d)
  have zeroRim(j:Zero):=c30rTod5_the_same_selected_zero_gravity_measurement_head_bounds_the_whole_true_solved_end_from_one_original_early_reference_rim
    R N Qe B C rooms depth sep j.val (D j.val) (a (some j.val)) (zMinimum j) (man (some j.val))
    G tre₀ (X j.val) (zHead j) (zGeo j) (fun y=>ins j.val 1 y) (ton₀ (some j.val))
  choose zDepth zDeep zBefore zCompact zRead zPay using zeroRim
  let s:ℕ→ℝ:=fun n=>(1/2:ℝ)^n*(1/2:ℝ)
  have bandOpen(n:ℕ):s n∈Ioo (0:ℝ) 1:=by
    have z:0<(1/2:ℝ)^n:=pow_pos (by norm_num) _
    have up:(1/2:ℝ)^n≤1:=pow_le_one₀ (by norm_num) (by norm_num)
    exact ⟨mul_pos z (by norm_num),by dsimp only [s];linarith only [up]⟩
  have sn(n:ℕ):s n∈Icc (s n) 1:=⟨le_rfl,(bandOpen n).2.le⟩
  have tend:Tendsto s atTop (𝓝 0):=by
    simpa only [s,zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:0≤(1/2:ℝ)) (by norm_num)).mul_const (1/2:ℝ)
  have stageSupply(n:ℕ)(E:Set Q)(Ec:IsCompact E):
      C30RTod6TheFixedBandStageContractOfTheSameOriginalDiagonal N Qe C B G L p₀ j₀ κ J₀ (s n) E:=
    continueBand (s n) (bandOpen n) E Ec
  -- Use the original selection once.  Its dependent Option matcher is
  -- identified pointwise before the stages and their functions are unpacked.
  let Family := fun (θ:∀j:Idx,Ang j→ℝ×ℝ×ℝ) =>
    let V₀:=c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook G (fun j:Idx=>j.isSome) θ
    let Stage:=fun j=>C30RTod6OnePhysicallyChosenDiagonalStage N Qe C B L p₀ j₀ κ V₀ (s j)
    let b:=(fun j (t:Stage j) (i:Idx)=>max (C.start i) (max (B.base i) (t.floor i))+(t.number:ℝ)+1)
    let K:=fun j (t:Stage j)=>c30rTod2ReadyActualPhaseCut B (fun i=>b j t i+1+Real.log 8+1)
    let d:=fun j (t:Stage j)=>t.physical.X.radius∘(Subtype.val:K j t→Q)
    let V:=fun j (t:Stage j)=>ActualFillingDouble (d j t)
    let Δ:=fun j (t:Stage j)=>t.physical.A.closedWrittenDoubleCover.repackNative L
    letI(j:ℕ)(t:Stage j):ChartedSpace SpaceModel (V j t):=(Δ j t).sameChartedSpace (d j t)
    letI(j:ℕ)(t:Stage j):IsManifold CutModel ∞ (V j t):=(Δ j t).sameDoubleIsManifold (d j t)
    let contact:=fun j (t:Stage j) (u:V j t→ᵇℝ) x=>c30rTod5NativeSharpContactGap t.physical.F
          (fun r y=>c30rTod2OriginalStationaryComparisonL N Qe r (t.physical.P.symm y)) (s j) u x
    ∃ts:∀j,Stage j,StrictMono (fun j=>(ts j).number) ∧ (∀i,Tendsto (fun j=>b j (ts j) i) atTop atTop) ∧
       ∃u:∀j,V j (ts j)→ᵇℝ,
         (∀j,q₀∈(ts j).physical.P.source ∧ C30RTod5ActualNormalizedSharpZero (ts j).physical.F ((ts j).physical.P q₀) (s j) (u j)) ∧
         ∀E:Set Q,IsCompact E→∃O:Set Q,IsOpen O ∧ q₀∈O ∧ E⊆O ∧
           ∀ᶠj in atTop,O⊆(ts j).physical.P.source ∧ ∀p∈O,0<contact j (ts j) (u j) ((ts j).physical.P p)
  have identify {θ:∀j:Idx,Ang j→ℝ×ℝ×ℝ} (orig:Family θ) (no:θ none=(fun _=>0)) (yes:∀i:I,θ (some i)=tr₀ i):Family tre₀:=by
    have eq:θ=tre₀:=funext (fun j=>by cases j with | none=>exact no | some i=>exact yes i)
    exact eq ▸ orig
  have picked:=c30rTod6_every_true_positive_parameter_branch_on_its_actual_phase_roster_pays_one_recentered_vanishing_stage_family_on_the_given_unchanged_book
      N Qe C B rooms depth a L dom κ p₀ j₀ J₀ G tr₀ lim₀ q₀ s s sn stageSupply
  obtain ⟨ts,mono,grows,u,pRoots,inCore⟩:=identify picked rfl (fun _=>rfl)
  let b(n:ℕ)(j:Idx):ℝ:=max (C.start j) (max (B.base j) ((ts n).floor j))+((ts n).number:ℝ)+1
  let c(n:ℕ)(j:Idx):ℝ:=b n j+1+Real.log 8+1
  let early(n:ℕ):=(ts n).early
  let orig(n:ℕ):=(ts n).origin
  let dur(n:ℕ):=(ts n).duration
  let st:=fun n=>(ts n).physical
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
  have roots(n:ℕ):C30RTod5ActualNormalizedSharpZero (F n) (base n) (s n) (u n):=(pRoots n).2
  have contacts(k₀:Set Q)(kc:IsCompact k₀):∃O:Set Q,IsOpen O ∧ k₀⊆O ∧ ∀ᶠ n in atTop,O⊆(pin n).source ∧
      ∀p∈O,0<c30rTod5NativeSharpContactGap (F n) (fun r x=>c30rTod2OriginalStationaryComparisonL N Qe r ((pin n).symm x)) (s n) (u n) (pin n p):=by
    obtain ⟨O,Oo,_,incl,next⟩:=inCore k₀ kc
    exact ⟨O,Oo,incl,next⟩
  have retained(k₀:Set Q)(kc:IsCompact k₀):∀ᶠn in atTop,k₀⊆(pin n).source:=by
    obtain ⟨O,_,inside,co⟩:=contacts k₀ kc
    exact co.mono (fun n paid=>inside.trans paid.1)
  have compactH:=c30rTod6_each_compact_of_the_original_orbit_space_pays_its_uniform_height_on_the_same_retained_actual_shrinking_stages_before_any_end_estimate_or_limit_is_assumed
    N Qe gap B L κ z zD calm s s (fun n=>(bandOpen n).1.le) sn (fun _=>_) p₀ j₀ b c early orig dur st q₀ u roots retained
  have compactBoth(k₀:Set Q)(kc:IsCompact k₀):∃a₀:ℝ,∀ᶠn in atTop,∀p∈k₀,p∈(pin n).source ∧ |u n (pin n p)|≤a₀:=by
    obtain ⟨a₀,bounds⟩:=compactH k₀ kc
    refine ⟨a₀,?_⟩
    filter_upwards [retained k₀ kc,bounds] with n inc hn
    exact fun p hp=>⟨inc hp,hn p hp⟩
  have lower(i:I)(ip:0<κ i):∃r>0,∃a₀>0,∀ρ∈Ioo (0:ℝ) r,∀p∈(B.log (some i)).source,(B.log (some i) p).1= -Real.log ρ→
       ∀s∈Icc (0:ℝ) 1,∀w:Q→ℝ,a₀≤(c30rPhysicalReadout N Qe s w p).2.1:=by
    have floor:=c30rTod6_the_original_matched_choice_of_each_actual_positive_end_itself_pays_the_single_uniform_horizontal_Ernst_denominator_for_all_physical_graphs_at_every_mark
      adm N Qe qa qb qψ R P i (D i) (e i) (U i).chart (J₀ i) (U i).time.t (a (some i)) (κ i) ip
      (B.ch (some i)) (zeroN i) (X i) (phase i) (B.angle (some i)) (own i)
    simpa only [(logs i).1] using floor
  have ac(n:ℕ)(p:E n):ContMDiffOn 𝓘(ℝ,SM) CutModel ∞ ((A n).chart p).symm ((A n).chart p).target:=by
    apply contMDiffOn_symm_of_mem_maximalAtlas
    rw [(st n).frameTag p]
    exact IsManifold.subset_maximalAtlas (I:=CutModel) (n:=∞) ⟨(st n).j p,rfl⟩
  let uc(n:ℕ)(p:E n):ContDiffOn ℝ 2 (u n∘((A n).chart p).symm) ((A n).chart p).target:=by
    have g : ContDiffOn ℝ ∞ (u n∘((A n).chart p).symm) ((A n).chart p).target :=
      contMDiffOn_iff_contDiffOn.mp ((roots n).1.comp_contMDiffOn (ac n p))
    exact g.of_le (by simp)
  let rg(n:ℕ):=((F n).nativeSharp (s n)).registerSameHeight 0 (u n) (uc n) (roots n).2.2.1
  let Nb(n:ℕ)(p:Q):ℝ:=(c30rTod2OriginalStationaryComparisonL N Qe (s n) ((pin n).symm (pin n p)))^(1/3:ℝ)/
    Real.sqrt (actualFillingCenteredNativePressure (A n) ((F n).nativeSharp (s n)) 0 (pin n p) (u n∘((A n).chart (pin n p)).symm))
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
  have costCopy:=innerAffine
  obtain ⟨affWidth,affP,α,αp,affPrice⟩:=costCopy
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
  have measured(i:I)(η:ℝ)(ηp:0<η):∃r>0,∀ρ∈Ioo (0:ℝ) r,∃M≥0,∀ᶠn in atTop,∀p∈(B.log (some i)).source,
       (B.log (some i) p).1= -Real.log ρ→|Nb n p|≤η ∧
       |(rg n).writtenFixedComparisonAngle (fun _=>0) (pin n p) ((A n).chart (pin n p) (pin n p))|≤M ∧
       (κ i=0→c30rOriginalF H (N.product (0,p)).val≤1/2):=by
    by_cases zi:κ i=0
    · let ix:Zero:=⟨i,zi⟩
      let j:Idx:=some i
      let bz:=zDepth ix
      let rim: Set Q:=(B.log j).symm '' ({bz}×ˢ(univ:Set (Y i)))
      obtain ⟨v,vv⟩:=compactBoth rim (zCompact ix)
      let B₀:=max 0 v
      have B₀p:0≤B₀:=le_max_left _ _
      have b0p:0≤bz:=((le_max_left _ _).trans (le_max_left _ _)).trans (zDeep ix).le
      have lz:a j≤bz:=((le_max_left _ _).trans (le_max_right _ _)).trans (zDeep ix).le
      have dz:Real.exp (-bz)≤(zHead ix).d:=by
        have a':-Real.log (zHead ix).d<bz:=((le_max_right _ _).trans (le_max_left _ _)).trans_lt (zDeep ix)
        rw [←Real.exp_log (zHead ix).dp]
        exact Real.exp_le_exp.mpr (by linarith only [a'])
      have hp:∀ᶠn in atTop,∀q∈(pin n).source,q∈(B.log j).source→bz≤(B.log j q).1→
          |u n (pin n q)|≤B₀+17*(Real.exp (-(B.log j q).1))^(-(1/2:ℝ)):=by
        filter_upwards [vv,(grows j).eventually (eventually_ge_atTop bz)] with n trace above
        let S:=st n
        have before:bz+Real.log 4<c n j:=by
          have logs:Real.log (4:ℝ)≤Real.log 8:=Real.log_le_log (by norm_num) (by norm_num)
          change bz≤b n j at above
          dsimp only [c]
          linarith only [above,logs]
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
          have here:x.val.2.val∈rim:=zRead ix _ xs atR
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
        have bound:=zPay ix (c n) (b n) S.plog S.φ S.X L S.A S.R (Icc (s n) (1:ℝ)) S.cap S.W
          ⟨(bandOpen n).2.le,le_rfl⟩ before above S.sourceRead S.entryRead S.targetRead (S.sides j) S.label oldGap
          (S.radial j).2.2.2.2.1 newGap S.installed kind tim sca slo shi S.capFields
          (s n) (sn n) ⟨(bandOpen n).1.le,(bandOpen n).2.le⟩ p₀ j₀ (A n) (F n) (base n) (u n) (roots n) (ac n) S.j S.frameTag (S.readAll (s n) (sn n)) B₀
          (fun x hx ht=>both x hx.1 ht)
        intro q qp qe qd
        have epoint:(pin n q).val.2.val=q:=by rw [show pin n q=actualFillingDoubleIncl (d n) true ⟨q,S.ret qp⟩ from (S.incl q qp).1];rfl
        have ps:(pin n q).val.2.val∈(B.log j).source ∧ bz≤(B.log j (pin n q).val.2.val).1:=by rw [epoint];exact ⟨qe,qd⟩
        have val:=bound (pin n q) ps
        change |u n (pin n q)|≤B₀+17*(Real.exp (-(B.log j (pin n q).val.2.val).1))^(-(1/2:ℝ)) at val
        rw [epoint] at val
        exact val
      have price:=c30rTod6_the_same_actual_extreme_measurement_chamber_pays_every_small_real_sphere_on_its_own_varying_band_roots_with_one_threshold_for_the_whole_original_angle
        (C:=Y i) N Qe E A F pin s (fun n=>⟨(bandOpen n).1.le,(bandOpen n).2.le⟩) base u roots ac (fun n=>(st n).lor (s n) (sn n)) gap T tRead
        (B.log j) (B.base j) (a j) bz B₀ (D i).P (zHead ix) (B.target j) (B.invSmooth j) lz (zBefore ix).le b0p dz B₀p retained hp
        (fun n p q hP hQ ext=>let v:=(st n).reg p hP q hQ ext;⟨v.1,v.2.1,v.2.2 (s n) (sn n)⟩) (affine i)
      obtain ⟨w,wp,paid⟩:=price η ηp
      refine ⟨w,wp,?_⟩
      intro ρ hρ
      obtain ⟨M,Mp,paid'⟩:=paid ρ hρ
      refine ⟨M,Mp,?_⟩
      filter_upwards [paid'] with n read
      intro q qe qd
      have h:=read q qe qd
      exact ⟨h.1,h.2.1,fun _=>h.2.2⟩
    · have ip:0<κ i:=lt_of_le_of_ne (kp i).1 (Ne.symm zi)
      have whole:=c30rTod6_the_original_selected_positive_end_on_the_actual_vanishing_stages_pays_all_its_native_lapses_and_angles_from_one_fixed_compact_oscillation
        R adm N Qe qa qb qψ P i (D i) (e i) (U i) (J₀ i) (a (some i)) κ ip (kp i).2 C B (logs i).1 (logs i).2.symm
        (zeroN i) (strong i) sep gap G tre₀ innerAffine ((pos₀ i ip).1 1 zero_lt_one) (man (some i)) (X i) (phase i) (own i) (owns i)
      obtain ⟨r,rp,M,Mp,paid⟩:=whole L p₀ j₀ s s (fun n=>(bandOpen n).1.le) sn b c early orig dur st (grows (some i)) base u roots compactBoth ac η ηp
      refine ⟨r,rp,?_⟩
      intro ρ hρ
      refine ⟨M,Mp,?_⟩
      filter_upwards [paid ρ hρ] with n proved
      intro p ps pd
      have v:=proved p ps pd
      exact ⟨v.1,v.2,fun bad=>(zi bad).elim⟩
  obtain ⟨seq,w,σ,seqMono,ws,w₀,σs,here,ends⟩:=
    c30rTod6_the_same_actual_phase_ready_positive_filling_stages_generate_their_unscaled_compact_heights_and_all_their_native_time_and_metric_inputs_for_one_final_uncut_physical_section
      N Qe T tS tRead tf gap C B rooms depth a L dom k eAF r AF (fun q h=>(rad q h).1) src (fun q=>congrArg Prod.fst (rd q))
      κ (fun i=>(kp i).1) innerAffine lower z zD calm s s (fun n=>(bandOpen n).1.le) sn tend (fun _=>_) p₀ j₀ b c early orig dur st q₀ u roots contacts measured
  refine ⟨Qe,adm,N,R,oe,ae,be,te,lip,origin,unit,na,nm,ne,nb,nt,ni,P,D,old,e,U,J₀,k,eAF,r,q₀,wOld,σOld,K,w,σ,
    raw,phys,rp,AF,rad,smOld,wOldZero,σOldS,?_,geomOld,tag,traceOld,mass,inh,boundOld,gap,ws,w₀,σs,?_,?_,?_⟩
  · intro p;have z:=graphsOld p;exact ⟨z.1,z.2.1,z.2.2.2⟩
  · intro p;have z:=here p;exact ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1⟩
  · intro i η ηp
    obtain ⟨g,_,paid⟩:=ends i η ηp
    exact ⟨g,by simpa only [(logs i).1] using paid⟩
  · refine ⟨fin,cp,C,B,T,a,L,κ,p₀,j₀,logs,rooms,depth,src,rd,tS,tRead,zeroN,man,kp,dom,(fun i=>man (some i)),X,phase,G,tr₀,own,ins,lim₀,ton₀,(fun j=>⟨zHead j,zAngle j,zGeoEx j⟩),unitHeights,s,b,c,early,orig,dur,bandOpen,tend,grows,st,u,seq,seqMono,roots,compactBoth,fun p=>(here p).2.2.2.2.2⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_same_original_unit_Jacobi_section_and_final_uncut_horizontal_section_retain_every_old_extreme_height_power_with_their_shared_true_parameter_roster
