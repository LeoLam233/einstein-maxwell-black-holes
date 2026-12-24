import C30RSeatSpin.OriginalPhysicalTheBareUnitClockCarriesTheSameUncutOldJacobiBookAndItsLiteralRawMaterialCollars
import C30RTod5TheAlreadySelectedOriginalOldBookNeedsOnlyItsOwnProvedInnerHeightsToPayTheWholeActualJacobiLapseAtEveryCountedEndR2
import C30RTod5TheSameUncutOriginalOldMaximalLimitKeepsTheExactInnerPowerHeightAndItsTrueExtremeScaledSmallness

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

def C30RTod5UnitUncutOldJacobiBookWithItsOwnWholeOriginalInnerTraces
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
                ∀i,∀ε>0,∃d:ℝ,∀q∈(U i).chart.source,d<((U i).chart q).1→|K.N q|<ε

set_option maxHeartbeats 0 in
/-- The selected unit-clock Jacobi book pays its own inner limits. Its
true compact solutions, subsequence, old height, canonical material
packets, and same measured lapse are all unchanged. -/
theorem c30rTod5_the_same_unit_uncut_old_Jacobi_book_pays_all_normalized_inner_traces_from_its_original_cofinal_height
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel)(τ:ℝ)
    (book:C30RTod2PhysicalUncutOldLimitBookWithItsOwnUnitADMJacobiAndRawCollars H core z₀ τ):
    C30RTod5UnitUncutOldJacobiBookWithItsOwnWholeOriginalInnerTraces H core z₀ τ:=by
  classical
  let Q:=C30RBase H
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
  obtain ⟨Qe,adm,R,oe,ae,be,te,lip,d0,fin,P,D,old,e,U,J₀,C,N,T,eAF,k,r,B,a,L,κ,p₀,j₀,
    raw,unit,phys,strong,tS,tRead,tf,rp,AF,rad,na,nm,ne,nb,nt,ni,src,rd,logs,zeroN,innerGerm,rooms,depth,late,dom,
    X,phase,G,kp,owns,cancel,own,ins,out,polar,h,z,zD,early,Kc,qi,calm,m,f,sol,zeroF,compact,far,inner,
    sub,w,σ,subm,ws,wzero,σS,graphs,geom,K,tag⟩:=book
  let I:=edgeComponents R.sectionSet
  let Y(i:I):=↥i.val
  let Idx:=Option I
  let Ang:=C30RTod5SharpRimAngle Y
  let Nov:=C30RTod5SharpRimVectorModel (I:=I)
  letI:Finite I:=fin
  letI:Fintype I:=Fintype.ofFinite I
  letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
  letI(i:I):ChartedSpace (ℝ×ℝ) (Y i):=B.ch (some i)
  letI:T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  let b(n:ℕ)(i:Idx):ℝ:=max (C.start i) (max (B.base i) (a i))+(n:ℝ)+1
  let c(n:ℕ)(i:Idx):ℝ:=b n i+1+Real.log 8+1
  let cut(n:ℕ):Set Q:=c30rTod5SameOriginalCut B.log (c (n+m))
  have inK(q:Q):∀ᶠ n in atTop,q∈cut n:=by
    have ev:∀ᶠ n in atTop,∃O:Set Q,IsOpen O ∧ ({q}:Set Q)⊆O ∧ O⊆cut n ∧
      ∀v∈O,∀i,v∈(B.log i).source→(B.log i v).1<b (n+m) i:=
      (tendsto_add_atTop_nat m).eventually (dom.2 {q} isCompact_singleton)
    filter_upwards [ev] with n h
    obtain ⟨O,_,ho,hcut,_⟩:=h
    exact hcut (ho (by simp))
  have wlaw(q:Q):c30rTod5CofinalNativeMaximalAt N Qe 1 q (c30rNativeHeight H w q):=(graphs q).2.2.2
  let sectionW:=restMassActualOriginalGraphSection H τ N w
  have wS:ContMDiff CutModel STModel ∞ sectionW:=by
    change ContMDiff CutModel STModel ∞ (fun q:Q=>(N.product (w q,q)).val)
    exact (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp
      (N.productSmooth.comp (ws.prodMk contMDiff_id))
  have wSp(q:Q)(v:TangentSpace CutModel q):let j:=mfderiv CutModel STModel sectionW q v;0≤H.g (sectionW q) j j:=by
    dsimp only
    by_cases hz:v=0
    · simp [hz]
    · exact le_of_lt (c30rTod5_the_actual_original_old_cofinal_maximal_germs_make_their_same_uncut_graph_spacelike_in_the_real_native_ADM_section N Qe w ws wlaw q v hz)
  have parts:=H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed
  have trace(i:I):∀ε>0,∃d:ℝ,∀q∈(U i).chart.source,d<((U i).chart q).1→|K.N q|<ε:=by
    obtain ⟨y,hy⟩:=i.property
    have isC:IsCompact i.val:=hy ▸ ((parts.2.1 y).2.1)
    have conn:IsConnected i.val:=hy ▸ ((parts.2.1 y).2.2).1
    letI:CompactSpace (Y i):=isCompact_iff_compactSpace.mp isC
    letI:Nonempty (Y i):=nonempty_subtype.mpr conn.nonempty
    letI:PreconnectedSpace (Y i):=isPreconnected_iff_preconnectedSpace.mp conn.isPreconnected
    letI:SecondCountableTopology (Y i):=ChartedSpace.secondCountable_of_sigmaCompact (ℝ×ℝ) (M:=Y i)
    have cycles:=every_inner_angular_label_of_the_actual_sharp_filling_atlas_and_its_own_original_logarithmic_exhaustion_fills_every_one_of_its_genuine_mod_two_cycles_without_another_chart_choice
      H C B rooms depth i (Classical.choice (inferInstance:Nonempty (Y i)))
    have pc:Continuous (fun v:ℝ×Y i=>(D i).P.eval v.1 v.2):=by
      rcases own i with plain|full|part
      · obtain ⟨up,T,u,V,n,model,_⟩:=plain
        letI:ChartedSpace (ℝ×ℝ) (Y i):=B.ch (some i)
        obtain ⟨_,_,_,_,_,_,_,_,ps,_,_,_,_,_⟩:=model
        exact ps.continuous
      · obtain ⟨_,_,_,_,packet⟩:=full
        obtain ⟨_,_,_,_,_,_,_,_,same,_⟩:=packet
        rw [←same]
        exact (phase i).smooth.continuous
      · obtain ⟨_,_,_,_,_,_,_,_,same,_⟩:=part
        rw [←same]
        exact (phase i).smooth.continuous
    obtain ⟨s₀,M₀,_,h₀⟩:=inner i
    have bound:=c30rTod5_the_same_uncut_original_old_limit_keeps_each_original_inner_end_power_height
      (B.log (some i)) (κ i) s₀ M₀ cut f sub w subm inK (fun q=>(graphs q).2.2.1) h₀
    have pay:=c30rTod5_the_same_named_old_uncut_graph_and_its_actual_proved_power_heights_pay_the_whole_normalized_Jacobi_lapse_trace.{uM,uS,uM}
      adm N Qe unit ae be te (ne.trans ae) (nb.trans be) (nt.trans te) K tag R P i (D i) old (U i) (e i) (J₀ i)
      (a (some i)) s₀ M₀ (κ i) cycles (zeroN i) pc (phys i)
    let t₀ : M→ℝ:=(U i).time.t
    have convert (χ:ChartedSpace (ℝ×ℝ) (Y i)) (eqχ:χ=(U i).charted):
        letI:=χ
        ∀(V:C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))
          (ph:C30RTod5ActualCommonCapAngularPhase V)(θ:Y i→OpenPartialHomeomorph (Y i) (ℝ×ℝ)),
        OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uM}
          adm N Qe R P i (D i) (e i) (U i).chart (J₀ i) t₀ (a (some i)) χ (κ i) V ph θ→
        C30RTod5ActualOldInnerPhysicalTravel (Y₀:=Y i) N (B.log (some i)) (a (some i)) (κ i) V ph→
        ∀ε>0,∃d:ℝ,∀q∈(U i).chart.source,d<((U i).chart q).1→|K.N q|<ε:=by
      subst χ
      letI:ChartedSpace (ℝ×ℝ) (Y i):=(U i).charted
      intro V ph θ selected move
      have fly:C30RTod5ActualOldInnerPhysicalTravel (Y₀:=Y i) N (U i).chart (a (some i)) (κ i) V ph:=by
        simpa only [(logs i).1] using move
      have h:∀q∈(U i).chart.source,s₀≤((U i).chart q).1→|w q|≤
          (if κ i=0 then M₀+17*(Real.exp (-((U i).chart q).1))^(-(1/2:ℝ))
            else M₀+5*(Real.exp (-s₀))^(1/2:ℝ)):=by
        simpa only [(logs i).1] using bound
      exact pay V ph θ selected fly ws wS wlaw h wSp
    exact convert (B.ch (some i)) (logs i).2 (X i) (phase i) (B.angle (some i)) (own i) (owns i).1
  exact ⟨Qe,adm,R,oe,ae,be,te,lip,d0,fin,P,D,old,e,U,J₀,C,N,T,eAF,k,r,B,a,L,κ,p₀,j₀,
    raw,unit,phys,strong,tS,tRead,tf,rp,AF,rad,na,nm,ne,nb,nt,ni,src,rd,logs,zeroN,innerGerm,rooms,depth,late,dom,
    X,phase,G,kp,owns,cancel,own,ins,out,polar,h,z,zD,early,Kc,qi,calm,m,f,sol,zeroF,compact,far,inner,
    sub,w,σ,subm,ws,wzero,σS,graphs,geom,K,tag,trace⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_unit_uncut_old_Jacobi_book_pays_all_normalized_inner_traces_from_its_original_cofinal_height
