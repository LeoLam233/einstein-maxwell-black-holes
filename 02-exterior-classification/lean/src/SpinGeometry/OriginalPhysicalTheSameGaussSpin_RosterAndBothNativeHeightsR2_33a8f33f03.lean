import C30RSeatSpin.OriginalPhysicalTheSameUncutGaussSpinBookKeepsItsCountedTerminalAndFullPairedFieldReaders
import C30RTod6OneAndTheSamePhysicalExteriorKeepsItsOriginalJacobiPowerHeightsWithItsActualUncutHorizontalLimitAndTheIdenticalCountedRoster
import C30RSeatSpin.OriginalPhysicalTheActualUnitExteriorContinuesEveryPositiveSharpParameterOnItsSameOriginalCofinalDoublesR4

/-! A common proof object exposes the original two embedded sections, their
    physical end data and the positive Gauss--Spin fields at the same limit.
    It never selects a second horizontal graph or a second original end. -/
namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace Matrix ContinuousLinearMap MeasureTheory
open C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.Recovery Tod3.SpinClifford
open Tod3.PairedGeometry Tod3.SpinEnd Tod3.SpinObstruction.C30RSeatSpin
open EMClassification.PairedFlux EMClassification.Tod3.C30RSeatFlux
open scoped ContDiff Topology Manifold NNReal BoundedContinuousFunction BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The actual uncut limit, original old maximal graph, raw inner marks,
literal harmonic chart, and positive Gauss--Spin geometry on one quotient.
The original convergent filling receipt is retained on that same height for
the two distinct types of inner-end analytic estimates. -/
def C30RTod2SameGaussSpinLimitKeepsTheSharedPhysicalEndRosterAndBothNativeHeights_and_its_original_ADM_ernst_receipt
    (H:ClassificationInput (M:=M) (S:=S))(τ:ℝ):Prop:=
    let Q:=C30RBase H
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
    ∃ (Qe:ActualNormalizedErnstPotentials H)(adm N:RestActualOriginalPhysicalEndReceipt H τ)
      (R:OriginalC30RSignedDegreeSection H),
      let I:=edgeComponents R.sectionSet
      let Y (i:I):=↥i.val
      ∃ (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(D:∀i:I,PhysicalReferenceForOneOriginalMark R i)
        (old C:ActualGraphNativeLogClockCollars Q (Option I))(e:∀i:I,OpenPartialHomeomorph Q (ℝ×Y i))
        (U:∀i:I,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=Y i) old (some i))
        (J₀:∀i:I,ℝ→Y i→M)(k:OpenPartialHomeomorph Q SpaceModel)
        (eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(r:ℝ)(base:Q)
        (w₁:Q→ℝ)(Ka:RestMassActualOneGraphNativeADMBook H τ N w₁ k)
        (w:Q→ℝ)(σ:Q→H.actualOutsideOpen)
        (n:ℕ)(mark:Fin n≃I)
        (W:∀i:I,ActualOriginalOldCutoffAndMaterialSphereForItsSameNormalizedClock R i (D i) C Ka.atlas)
        (eOld:OpenPartialHomeomorph Q SpaceModel)(o:Q)(pADM:NNReal),
        N.a=1 ∧ N.electric=Qe.a ∧ N.magnetic=Qe.b ∧ N.twist=Qe.ψ ∧
        0<N.sameADMMass ∧ (∀p,0<Ka.N p ∧ Ka.N p<1) ∧
        (∀x∈H.outside,c30rOriginalF H x<1) ∧
        ContMDiff CutModel RModel ∞ w₁ ∧ w₁ base=0 ∧
        (∀p,c30rTod5CofinalNativeMaximalAt N Qe 1 p (c30rNativeHeight H w₁ p)) ∧ Ka.hasNativeWindows ∧
        ContMDiff CutModel RModel ∞ w ∧ w base=0 ∧ ContMDiff CutModel STModel ∞ σ ∧
        (∀p,σ p=N.product (w p,p) ∧ H.actualOrbitProjection (σ p)=p ∧
          c30rZeroPhysicalGraphLaw N Qe p (c30rNativeHeight H w p)) ∧
        C30RTod2LiteralRawCollarsOnTheirActualClockRoster R D old e ∧
        (∀i:I,OriginalCountedTerminalFieldsReadOnThisGlobalClocksActualLocalTimeAndZeroSection R P i (D i) (e i) (U i).time.t (J₀ i)) ∧
        (∀i,(C.room (some i):Set Q)=(U i).chart.source ∧ C.depth (some i)=fun p=>((U i).chart p).1) ∧
        (∀i,∀ε>0,∃b:ℝ,∀p∈(C.room (some i):Set Q),b≤C.depth (some i) p→
          |c30rTod2ActualFinalCanonicalGaussKillingLapse N Qe w p|<ε) ∧
        C30RTod6TheUncutHeightKeepsItsOwnConvergentSequenceOfActualMarkedSharpFillings H N adm Qe R P D old e U J₀ eAF base w ∧
        C30RTod6TheseTwoNativeSectionsKeepTheirOneCommonOriginalRimRosterAndBothActualSolutionFamilies H N adm Qe R P D old e U J₀ eAF base w₁ w ∧
        adm.orientation=Qe.o ∧ adm.electric=Qe.a ∧ adm.magnetic=Qe.b ∧ adm.twist=Qe.ψ ∧
        N.a=adm.a ∧ N.m=adm.m ∧ N.electric=adm.electric ∧ N.magnetic=adm.magnetic ∧ N.twist=adm.twist ∧
        (∀p,N.A.inverseChart p=adm.A.inverseChart p) ∧ Nonempty (Fin n) ∧
        Pairwise (fun i j:Fin n=>Disjoint (W (mark i)).I.source (W (mark j)).I.source) ∧
        (let T:Option (Fin n)→ℕ→Set Q:=fun
          | none,j=>{q|q∈k.source ∧ Real.exp (j:ℝ)<‖k q‖}
          | some i,j=>{q|q∈(W (mark i)).I.source ∧ (j:ℝ)<((W (mark i)).I q).1}
         ∀j,IsCompact (⋃i,T i j)ᶜ) ∧
        N.productRadius≤r ∧ N.cutRadius≤r ∧ 0<r ∧
        C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF r ∧
        (∀p∈eAF.source,(eAF p).1=Real.log ‖k p‖ ∧ (eAF p).2.val=‖k p‖⁻¹ • k p) ∧
        eOld.target={y:SpaceModel|r<‖y‖} ∧ eOld.source=(C.room none:Set Q) ∧
        eOld.source={q:Q|q∈k.source ∧ r<‖k q‖} ∧
        (eOld:Q→SpaceModel)=(k:Q→SpaceModel) ∧ (eOld.symm:SpaceModel→Q)=(k.symm:SpaceModel→Q) ∧
        o∈eOld.source ∧ ContMDiffOn CutModel NativeSpaceModel ∞ eOld eOld.source ∧
        ContMDiffOn NativeSpaceModel CutModel ∞ eOld.symm eOld.target ∧
        (∀y∈eOld.target,(N.product (0,eOld.symm y)).val=
          restMassActualOriginalHarmonicTailPoint H N.a N.a0 N.m N.A.inverseChart (restTimeWrittenSlice τ y)) ∧
        pADM<1 ∧ LipschitzWith pADM (normOriginalRestHarmonicSpatialDisplacement N.u) ∧
        normOriginalRestHarmonicSpatialDisplacement N.u 0=0 ∧
        C30RTod2ActualPositiveGaussSpinWithTheSameFullPhysicalElectricAndShiftCurvature N Qe w eAF eOld o r

private theorem the_shared_roster_outer_log_target_from_its_literal_lifted_writer
    {Q:Type*}[TopologicalSpace Q]
    (e:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
    (l:OpenPartialHomeomorph Q (ℝ×ULift ActualEndUnitSphere)) (a:ℝ)
    (tar:l.target=Ioi a×ˢ(univ:Set (ULift ActualEndUnitSphere)))
    (src:l.source=e.source)(writ:∀p,l p=((e p).1,ULift.up (e p).2)):
    e.target=Ioi a×ˢ(univ:Set ActualEndUnitSphere):=by
  ext y
  constructor
  · intro hy
    have pp : e.symm y∈l.source := by rw [src];exact e.map_target hy
    have t := l.map_source pp
    rw [writ,e.right_inv hy,tar] at t
    exact ⟨t.1,mem_univ _⟩
  · intro hy
    let z : ℝ×ULift ActualEndUnitSphere := (y.1,ULift.up y.2)
    have h : z∈l.target := by rw [tar];exact ⟨hy.1,mem_univ _⟩
    let p := l.symm z
    have pE : p∈e.source := src ▸ l.map_target h
    have read : l p=z := l.right_inv h
    have eq : e p=y := by
      have q := (writ p).symm.trans read
      have first := congrArg (fun v:ℝ×ULift ActualEndUnitSphere=>v.1) q
      have second := congrArg (fun v:ℝ×ULift ActualEndUnitSphere=>v.2.down) q
      exact Prod.ext first second
    exact eq ▸ e.map_source pE

theorem c30rTod2_the_same_two_actual_solved_sections_keep_their_complete_physical_roster_in_the_native_Gauss_Spin_book_and_its_original_ADM_ernst_receipt
    (H:ClassificationInput (M:=M) (S:=S))(τ:ℝ)
    (solved:C30RTod6OriginalUnitAndUncutHorizontalSectionsRetainTheirFullNativeDataAndEveryOriginalJacobiHeightPower H τ):
    C30RTod2SameGaussSpinLimitKeepsTheSharedPhysicalEndRosterAndBothNativeHeights_and_its_original_ADM_ernst_receipt H τ:=by
  classical
  let Q:=C30RBase H
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
  obtain ⟨Qe,adm,N,R,oe,ae,be,te,lip,origin,unit,na,nm,ne,nb,nt,ni,P,D,old,e,U,J₀,k,eAF,r,base,w₁,σ₁,Ka,w,σ,
    raw,phys,rp,AF,rad,ws₁,w₁₀,σ₁s,oldGraph,oldNormal,tag,oldTails,mass,inh,subunit,gap,ws,w₀,σs,graph,tails,paid⟩:=solved
  let I:=edgeComponents R.sectionSet
  have readOld (q:Q):c30rTod5CofinalNativeMaximalAt N Qe 1 q (c30rNativeHeight H w₁ q):=(oldGraph q).2.2
  have law (q:Q):c30rZeroPhysicalGraphLaw N Qe q (c30rNativeHeight H w q):=(graph q).2.2.1
  have qa:=ne.trans ae
  have qb:=nb.trans be
  have qψ:=nt.trans te
  have shared:=paid
  obtain ⟨fin,cp,C,B,T,a,L,κ,p₀,j₀,logs,room,depth,src,writ,timeSmooth,timeRead,
    zeroTime,man,kpos,domains,mc,X,phase,G,tr,owned,oldFields,nativeTrace,fieldsOne,zGoods,_,more⟩:=paid
  have saved:C30RTod6TheUncutHeightKeepsItsOwnConvergentSequenceOfActualMarkedSharpFillings
      H N adm Qe R P D old e U J₀ eAF base w:=
    ⟨fin,cp,C,B,T,a,L,κ,p₀,j₀,logs,room,depth,src,writ,timeSmooth,timeRead,zeroTime,man,kpos,domains,
      mc,X,phase,G,tr,owned,oldFields,nativeTrace,fieldsOne,zGoods,more⟩
  letI:Finite I:=fin
  let l:=B.log none
  let a₀:=B.base none
  have ltar:l.target=Ioi a₀×ˢ(univ:Set (ULift ActualEndUnitSphere)):=B.target none
  have lsrc:l.source=eAF.source:=src
  have lread:∀p,l p=((eAF p).1,ULift.up (eAF p).2):=writ
  have targ:=the_shared_roster_outer_log_target_from_its_literal_lifted_writer eAF l a₀ ltar lsrc lread
  have room0:(C.room none:Set Q)=l.source:=room none
  have depth0:C.depth none=fun p=>(l p).1:=depth none
  have regs (i:I):(C.room (some i):Set Q)=(U i).chart.source ∧
      C.depth (some i)=fun p=>((U i).chart p).1:=by
    rw [room (some i),depth (some i),(logs i).1]
    exact ⟨rfl,rfl⟩
  have qroom:(C.room none:Set Q)=eAF.source:=room0.trans lsrc
  have qdepth:C.depth none=fun p=>(eAF p).1:=depth0.trans (funext (fun p=>congrArg Prod.fst (lread p)))
  have rad₁(p:Q)(h:p∈eAF.source):(eAF p).1=Real.log ‖k p‖:=(rad p h).1
  obtain ⟨n,mark,W,eOld,o,pADM,non,sep,cof,pr,cr,rpos,round,er,es,lit,back,ho,kf,kb,zero,pP,pLip,pOrig⟩ :=
    c30rTod2_the_same_solved_old_atlas_pays_its_literal_forward_marks_and_harmonic_room_without_reselecting_a_section
      adm N ni lip origin R inh D old C e U raw k eAF r rp AF rad₁ l a₀ ltar room0 depth0 regs lsrc lread Ka
  have trace:∀i,∀ε>0,∃b:ℝ,∀p∈(C.room (some i):Set Q),b≤C.depth (some i) p→
      |c30rTod2ActualFinalCanonicalGaussKillingLapse N Qe w p|<ε:=
    c30rTod2_the_original_counted_logarithmic_tails_control_the_same_final_Gauss_normal_lapse
      N Qe unit qa qb qψ w gap C (fun i=>(U i).chart) (fun i=>(regs i).1) (fun i=>(regs i).2) tails ws law
  have gauss : C30RTod2ActualPositiveGaussSpinWithTheSameFullPhysicalElectricAndShiftCurvature N Qe w eAF eOld o r :=
    the_same_solved_unit_atlas_and_uncut_graph_keep_their_native_electric_and_shift_curvature_on_the_actual_positive_spin_book
      adm N Qe unit qa qb qψ R old C U regs eAF a₀ targ qroom qdepth Ka tag mass subunit gap
      eOld o ho r rpos round er lit rad₁ kf kb ws₁ readOld ws law
  refine ⟨Qe,adm,N,R,P,D,old,C,e,U,J₀,k,eAF,r,base,w₁,Ka,w,σ,n,mark,W,eOld,o,pADM,unit,qa,qb,qψ,
    mass,subunit,gap,ws₁,w₁₀,readOld,tag,ws,w₀,σs,?_,raw,phys,regs,trace,saved,shared,oe,ae,be,te,na,nm,ne,nb,nt,ni,non,sep,cof,pr,cr,rpos,AF,rad,
    round,er,es,lit,back,ho,kf,kb,zero,pP,pLip,pOrig,gauss⟩
  intro p
  exact ⟨(graph p).1,(graph p).2.1,law p⟩

theorem c30rTod2_the_original_closed_AF_exterior_owns_its_Gauss_Spin_limit_and_the_literal_roster_of_its_two_solved_sections_and_its_original_ADM_ernst_receipt
    (H:ClassificationInput (M:=M) (S:=S))(closedAF:H.HasOneOriginalClosedPhysicalAFDecomposition)(τ:ℝ) :
    ∃(z₀:H.FarLabel)(Q₀:ActualNormalizedErnstPotentials H)(D:RestActualOriginalPhysicalEndReceipt H τ),
      D.orientation=Q₀.o ∧ D.electric=Q₀.a ∧ D.magnetic=Q₀.b ∧ D.twist=Q₀.ψ ∧
      let H' := knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)
      H'.g=H.g ∧ H'.F=H.F ∧ H'.T=(fun x=>D.a⁻¹ • H.T x) ∧
      H'.selectedEnd.ι=H.selectedEnd.ι ∧ H'.cut.inclusion=H.cut.inclusion ∧ H'.endCount=H.endCount ∧ H'.outside=H.outside ∧
      NormalizesAtEnd H' 1 ∧
      (∀τ' (D':RestActualOriginalPhysicalEndReceipt H' τ'),D'.a=1) ∧
      C30RTod2SameGaussSpinLimitKeepsTheSharedPhysicalEndRosterAndBothNativeHeights_and_its_original_ADM_ernst_receipt H' τ:=by
  let core:=(H.the_same_compact_part_and_original_closed_AF_charts_are_equivalent_to_the_original_cofinal_compact_core).mp closedAF
  obtain ⟨z₀,Q,D,oe,ea,eb,et,gg,ff,tt,ι,cut,cnt,doc,normal,every,book⟩:=
    c30rTod2_the_original_closed_AF_decomposition_itself_supplies_every_physical_positive_band H closedAF τ
  let H':=knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)
  exact ⟨z₀,Q,D,oe,ea,eb,et,gg,ff,tt,ι,cut,cnt,doc,normal,every,
    c30rTod2_the_same_two_actual_solved_sections_keep_their_complete_physical_roster_in_the_native_Gauss_Spin_book_and_its_original_ADM_ernst_receipt H' τ
      (c30rTod6_the_same_original_unit_Jacobi_section_and_final_uncut_horizontal_section_retain_every_old_extreme_height_power_with_their_shared_true_parameter_roster H' core z₀ τ book)⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_the_same_two_actual_solved_sections_keep_their_complete_physical_roster_in_the_native_Gauss_Spin_book_and_its_original_ADM_ernst_receipt
#print axioms EMClassification.Tod4.c30rTod2_the_original_closed_AF_exterior_owns_its_Gauss_Spin_limit_and_the_literal_roster_of_its_two_solved_sections_and_its_original_ADM_ernst_receipt
