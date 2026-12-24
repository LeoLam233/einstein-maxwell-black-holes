import C30RTod5TheSameUnitUncutOldBookPaysAllItsOriginalNormalizedJacobiTracesFromItsOwnSolvedCofinalHeightR4
import C30RSeatSpin.OriginalPhysicalTheSameSolvedOldBookAndItsActualNormalizedTerminalsPayPositiveMassAndTheTrueDeformationBeforeAnyRawAngularRechart

/-! The actual normalized end limits are taken from the very same solved
old book. The stationary metric, original Ernst gauge, old global
section, original compact solutions and all material marks are kept.
The positive mass and openness of the deformation denominators are
proved before continuing the positive-parameter compact graph. -/
namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci Tod3.Recovery Tod3.StationaryTransform Tod3.SpinClifford Tod3.SwitchedFlux
open Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology Manifold ContDiff NNReal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

def C30RTod2TheSameSolvedUnitOldBookAlreadyOpensItsCanonicalDeformation
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel)(τ:ℝ)  : Prop :=
    let Q:=OrbitSpace H.flow H.outside
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
    ∃ (Qe:ActualNormalizedErnstPotentials H)(adm:RestActualOriginalPhysicalEndReceipt H τ)
      (R:OriginalC30RSignedDegreeSection H),
      adm.orientation=Qe.o ∧ adm.electric=Qe.a ∧ adm.magnetic=Qe.b ∧ adm.twist=Qe.ψ ∧
      (∃k:NNReal,k<1 ∧ LipschitzWith k (normOriginalRestHarmonicSpatialDisplacement adm.u)) ∧
      normOriginalRestHarmonicSpatialDisplacement adm.u 0=0 ∧
      let I:=edgeComponents R.sectionSet
      let Y(i:I):=↥i.val
      let Idx:=Option I
      let Ang:=C30RTod5SharpRimAngle Y
      let Nov:=C30RTod5SharpRimVectorModel (I:=I)
      ∃ fin:Finite I,
      letI:Finite I:=fin
      ∃ (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(D:∀i:I,PhysicalReferenceForOneOriginalMark R i)
        (old:ActualGraphNativeLogClockCollars Q Idx)
        (e:∀i:I,OpenPartialHomeomorph Q (ℝ×Y i))
        (U:∀i:I,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=Y i) old (some i))
        (J₀:∀i:I,ℝ→Y i→M)
        (C:ActualGraphNativeLogClockCollars Q Idx)(N:RestActualOriginalPhysicalEndReceipt H τ)(T:M→ℝ)
        (eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(k:OpenPartialHomeomorph Q SpaceModel)(r:ℝ)
        (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)(a:Idx→ℝ)(L:(ℝ×(ℝ×ℝ))≃L[ℝ]SpaceModel)
        (κ:I→ℝ)(p₀:Bool×Q)(j₀:(Σ j:Idx,Ang j)),
        C30RTod2LiteralRawCollarsOnTheirActualClockRoster R D old e ∧ N.a=1 ∧
        (∀i,OriginalCountedTerminalFieldsReadOnThisGlobalClocksActualLocalTimeAndZeroSection R P i (D i) (e i) (U i).time.t (J₀ i)) ∧
        (∀i,OriginalAllFourPhysicalCanonicalRimsKeepTheirExactOrdinaryPacketAngularStructureAndTheActualAllTimeMarkedMixedTransport
          adm Qe R P i (D i) (e i) (U i).charted (U i).time.t (J₀ i)) ∧
        ContMDiffOn STModel RModel ∞ T H.outside ∧
        (∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p)) ∧
        (∀p∈H.outside,∀w:TVec p,FutureCausal H.g H.timeDirection p w→
          0<actualStationaryRealTangent (mfderiv STModel RModel T p w)) ∧
        0<r ∧ C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF r ∧
        (∀q∈eAF.source,(eAF q).1=Real.log ‖k q‖ ∧ (eAF q).2.val=‖k q‖⁻¹ • k q) ∧
        N.a=adm.a ∧ N.m=adm.m ∧ N.electric=adm.electric ∧ N.magnetic=adm.magnetic ∧
        N.twist=adm.twist ∧ (∀q,N.A.inverseChart q=adm.A.inverseChart q) ∧
        (B.log none).source=eAF.source ∧ (∀q,B.log none q=((eAF q).1,ULift.up (eAF q).2)) ∧
        (∀i:I,B.log (some i)=(U i).chart ∧ B.ch (some i)=(U i).charted) ∧
        (∀i s,s>a (some i)→∀y,(N.product (0,(U i).chart.symm (s,y))).val=J₀ i s y) ∧
        (∀i (p:H.actualOutsideOpen),H.actualOrbitProjection p∈(B.log (some i)).source→
          a (some i)<(B.log (some i) (H.actualOrbitProjection p)).1→T=ᶠ[𝓝 p.val](U i).time.t) ∧
        (∀i,(C.room i:Set Q)=(B.log i).source) ∧
        (∀i,C.depth i=fun q=>(B.log i q).1) ∧ (∀i,C.start i≤a i) ∧
        C30RTod5AllActualCofinalFillingDomainsAndTheirLiteralSignedSwitchScales C B a L ∧
        letI : ∀ i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
        letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Ang none):=B.ch none
        letI (i:I):ChartedSpace (ℝ×ℝ) (Y i):=B.ch (some i)
        ∃ (X:∀i:I,C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))
          (phase:∀i:I,C30RTod5ActualCommonCapAngularPhase (X i))
          (G:C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang),
        (∀i,0≤κ i ∧ (U i).cut≤a (some i)) ∧
        (∀i,C30RTod5ActualMatchedInnerCapPaysOldAndActivePhysicalTests (Y:=Y) N Qe i
          (B.log (some i)) (a (some i)) (κ i) (X i) (phase i) (B.angle (some i))) ∧
        (∀i,C30RTod5ActualCapHasItsNativeDensitizedAngularCancellation (X i)) ∧
        (∀i,OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uM}
          adm N Qe R P i (D i) (e i) (U i).chart (J₀ i) (U i).time.t (a (some i))
          (B.ch (some i)) (κ i) (X i) (phase i) (B.angle (some i))) ∧
        (∀i:I,∀s y,G.Γ (some i) s y=(X i).Γ y ∧ G.γ (some i) s y=(X i).γ y ∧
          G.Yfield (some i) s y=(X i).Y y ∧ G.Wfield (some i) s y=(X i).W y) ∧
        (∀s y,G.Γ none s y=1 ∧ G.γ none s y=
          @c30rTod5ActualOuterIntrinsicRoundGram (Ang none) _ (B.ch none) ((Homeomorph.ulift:Ang none≃ₜActualEndUnitSphere):Ang none→ActualEndUnitSphere) y ∧
          G.Yfield none s y=0 ∧ G.Wfield none s y=0) ∧
        (let Iₙ:=𝓘(ℝ,EuclideanSpace ℝ (Fin 2))
         let lift:Ang none≃ₜActualEndUnitSphere:=Homeomorph.ulift
         ContMDiff Iₙ (𝓡 2) ∞ lift ∧ ContMDiff (𝓡 2) Iₙ ∞ lift.symm) ∧
        ∃ (h:Idx→ℝ)(z:H.FarLabel)(zD:H.selectedEnd.ι z.val∈H.outside),
          let K₀:=c30rTod5SameOriginalCut B.log h
          let q₀:=H.actualOrbitProjection ⟨H.selectedEnd.ι z.val,zD⟩
          let b (n:ℕ)(i:Idx):ℝ:=max (C.start i) (max (B.base i) (a i))+(n:ℝ)+1
          let c (n:ℕ)(i:Idx):ℝ:=b n i+1+Real.log 8+1
          (∀i,B.base i<h i) ∧ IsCompact K₀ ∧ q₀∈K₀ ∧
          (let x:=(N.product (0,q₀)).val;H.g x (H.T x) (H.T x)<0) ∧

          ∃(m:ℕ)(f:ℕ→Q→ℝ),
            (∀n,C30RTod5TheActualSolvedPhysicalHeightWithItsOriginalNativePowerBarrierRooms
              N Qe B L (b (n+m)) (c (n+m)) κ G p₀ j₀ q₀ (f n)) ∧
            (∀n,f n q₀=0) ∧
            (∀L:Set Q,IsCompact L→∃A:ℝ,∀ᶠ n in atTop,∀q∈L,|f n q|≤A) ∧
            (∃r₀ H₀:ℝ,1<r₀ ∧ 0≤H₀ ∧
              ∀ᶠ n in atTop,∀q∈c30rTod5SameOriginalCut B.log (c (n+m)),q∈(B.log none).source→
                ‖k q‖∈Ioo r₀ (2*c30rTod5OriginalRatioScale true (c (n+m) none))→|f n q|≤H₀) ∧
            (∀i:I,∃s₀ B₀:ℝ,C.start (some i)<s₀ ∧
              ∀ᶠ n in atTop,∀q∈c30rTod5SameOriginalCut B.log (c (n+m)),q∈(B.log (some i)).source→
                s₀≤(B.log (some i) q).1→
                |f n q|≤(if κ i=0 then B₀+17*(Real.exp (-(B.log (some i) q).1))^(-(1/2:ℝ))
                  else B₀+5*(Real.exp (-s₀))^(1/2:ℝ))) ∧
            letI:=H.actualOrbitIsManifold
            ∃(sub:ℕ→ℕ)(w:Q→ℝ)(σ:Q→H.actualOutsideOpen),
              StrictMono sub ∧ ContMDiff CutModel RModel ∞ w ∧ w q₀=0 ∧
              ContMDiff CutModel STModel ∞ σ ∧
              (∀p,σ p=N.product (w p,p) ∧ H.actualOrbitProjection (σ p)=p ∧
                Tendsto (fun n=>f (sub n) p) atTop (𝓝 (w p)) ∧
                c30rTod5CofinalNativeMaximalAt N Qe 1 p (c30rNativeHeight H w p)) ∧
              (∀p,
                let v:=c30rNativeHeight H w p
                let y:=c30rModelCenter H p
                let G:=c30rSourceMetric N p
                let z:=c30rHeightPoint v y
                let m:=(σ p).val
                let N₀:=(Real.sqrt (stationaryGraphPressure G (c30rHeightSlope v) z))⁻¹
                let n:=mfderiv STModel STModel (c30rSourceRoom N p) z (stationaryGraphNormalCoord G (c30rHeightSlope v) z)
                H.g m n n= -1 ∧
                (∀e:SpaceModel,H.g m n (mfderiv CutModel STModel (c30rLocalGraphInSpacetime N p v) y e)=0) ∧
                -H.g m n (H.T m)=N₀ ∧ 0<N₀) ∧
              ∃ K : RestMassActualOneGraphNativeADMBook H τ N w k,K.hasNativeWindows ∧
                (∀i,∀ε>0,∃d:ℝ,∀q∈(U i).chart.source,d<((U i).chart q).1→|K.N q|<ε) ∧
                0<N.sameADMMass ∧ Nonempty I ∧
                (∀q,0<K.N q ∧ K.N q<1) ∧
                ∀x∈H.outside,
                  let fₓ:=c30rOriginalF H x
                  let U₀:ℂ:=(1-knActualRawPhysicalMarkedErnst H N x)/2
                  fₓ<1 ∧ 0<U₀.re ∧ (∀l∈Icc (0:ℝ) 1,0<1-l*fₓ) ∧
                    ∀s∈Icc (0:ℝ) 1,0<Complex.normSq ((s:ℂ)+(1-(s:ℂ))*U₀)


theorem c30rTod2_the_selected_original_unit_book_and_its_proved_terminal_limits_pay_the_actual_positive_mass_and_the_full_deformation_denominator_price
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel)(τ:ℝ)
    (book:C30RTod5UnitUncutOldJacobiBookWithItsOwnWholeOriginalInnerTraces H core z₀ τ) :
    C30RTod2TheSameSolvedUnitOldBookAlreadyOpensItsCanonicalDeformation H core z₀ τ := by
  classical
  let Q:=OrbitSpace H.flow H.outside
  letI : ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  letI : Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
  obtain ⟨Qe,adm,R,oe,ae,be,te,lip,d0,fin,P,D,old,e,U,J₀,C,N,T,eAF,k,r,B,a,L,κ,p₀,j₀,
    raw,unit,phys,strong,tS,tRead,tf,rp,AF,rad,na,nm,ne,nb,nt,ni,src,rd,logs,zeroN,innerGerm,rooms,depth,late,dom,
    X,phase,G,kp,owns,cancel,own,ins,out,polar,h,z,zD,early,Kc,qi,calm,m,f,sol,zeroF,compact,far,inner,
    sub,w,σ,subm,ws,wzero,σS,graphs,geom,K,tag,trace⟩:=book
  let I:=edgeComponents R.sectionSet
  let Y(i:I):=↥i.val
  letI : Finite I:=fin
  letI : Fintype I:=Fintype.ofFinite I
  have afCopy:=AF
  obtain ⟨R₀,_,_,_,_,ES,_,_,cut⟩:=afCopy
  have outerRoom : (C.room none:Set Q)=eAF.source := (rooms none).trans src
  have outer (q:Q) (hq:q∈(C.room none:Set Q)) :
      q∈k.source ∧ 0<‖k q‖ ∧ C.depth none q=Real.log ‖k q‖ := by
    have hE : q∈eAF.source := outerRoom ▸ hq
    have hK : q∈{q:Q|q∈k.source ∧ r<‖k q‖} := ES ▸ hE
    refine ⟨hK.1,rp.trans hK.2,?_⟩
    calc
      _=(B.log none q).1 := congrFun (depth none) q
      _=(eAF q).1 := congrArg Prod.fst (rd q)
      _=_ := (rad q hE).1
  have same (i:I) : (C.room (some i):Set Q)=(U i).chart.source ∧
      C.depth (some i)=(fun q=>((U i).chart q).1) := by
    refine ⟨(rooms (some i)).trans (congrArg (fun k:OpenPartialHomeomorph Q (ℝ×Y i)=>k.source) (logs i).1),?_⟩
    rw [depth (some i),(logs i).1]
  have non (i:I) : Nonempty (Y i) := by
    obtain ⟨x,hx⟩ := i.property
    exact ⟨⟨x,hx ▸ mem_connectedComponent⟩⟩
  obtain ⟨mass,inh,bound,_,deform⟩ :=
    the_actual_normalized_terminal_traces_of_the_same_solved_unit_old_graph_pay_positive_original_ADM_mass_and_the_true_canonical_deformation_without_a_raw_sphere_rechart
      N unit K tag cut (I:=I) (Y:=Y) non C (fun i=>(U i).chart) (fun i=>(U i).low)
      (fun i=>(U i).target) same outer trace ws
  exact ⟨Qe,adm,R,oe,ae,be,te,lip,d0,fin,P,D,old,e,U,J₀,C,N,T,eAF,k,r,B,a,L,κ,p₀,j₀,
    raw,unit,phys,strong,tS,tRead,tf,rp,AF,rad,na,nm,ne,nb,nt,ni,src,rd,logs,zeroN,innerGerm,rooms,depth,late,dom,
    X,phase,G,kp,owns,cancel,own,ins,out,polar,h,z,zD,early,Kc,qi,calm,m,f,sol,zeroF,compact,far,inner,
    sub,w,σ,subm,ws,wzero,σS,graphs,geom,K,tag,trace,mass,inh,bound,deform⟩

theorem c30rTod2_the_bare_original_exterior_in_its_actual_unit_clock_owns_one_completed_old_book_and_pays_its_real_positive_mass_and_the_canonical_deformation
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel)(τ:ℝ) :
    ∃(Q₀:ActualNormalizedErnstPotentials H)(D:RestActualOriginalPhysicalEndReceipt H τ),
      D.orientation=Q₀.o ∧ D.electric=Q₀.a ∧ D.magnetic=Q₀.b ∧ D.twist=Q₀.ψ ∧
      let H' := knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)
      H'.g=H.g ∧ H'.F=H.F ∧ H'.T=(fun x=>D.a⁻¹ • H.T x) ∧
      H'.selectedEnd.ι=H.selectedEnd.ι ∧ H'.cut.inclusion=H.cut.inclusion ∧ H'.endCount=H.endCount ∧ H'.outside=H.outside ∧
      NormalizesAtEnd H' 1 ∧
      (∀τ' (D':RestActualOriginalPhysicalEndReceipt H' τ'),D'.a=1) ∧
      C30RTod2TheSameSolvedUnitOldBookAlreadyOpensItsCanonicalDeformation H'
        (show H'.OriginalMarkedCofinalCore from core) (show H'.FarLabel from z₀) τ := by
  obtain ⟨Q₀,D,oe,ea,eb,et,gg,ff,tt,far,cut,cnt,doc,one,every,book⟩:=
    c30rTod2_the_bare_physical_DOC_in_its_own_ADM_unit_clock_has_one_actual_uncut_old_Ka_book_and_the_same_literal_raw_material_collars H core z₀ τ
  let H' := knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)
  let core' : H'.OriginalMarkedCofinalCore:=core
  let z' : H'.FarLabel:=z₀
  have traced := c30rTod5_the_same_unit_uncut_old_Jacobi_book_pays_all_normalized_inner_traces_from_its_original_cofinal_height H' core' z' τ book
  exact ⟨Q₀,D,oe,ea,eb,et,gg,ff,tt,far,cut,cnt,doc,one,every,
    c30rTod2_the_selected_original_unit_book_and_its_proved_terminal_limits_pay_the_actual_positive_mass_and_the_full_deformation_denominator_price
      H' core' z' τ traced⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_selected_original_unit_book_and_its_proved_terminal_limits_pay_the_actual_positive_mass_and_the_full_deformation_denominator_price
#print axioms EMClassification.Tod4.c30rTod2_the_bare_original_exterior_in_its_actual_unit_clock_owns_one_completed_old_book_and_pays_its_real_positive_mass_and_the_canonical_deformation
