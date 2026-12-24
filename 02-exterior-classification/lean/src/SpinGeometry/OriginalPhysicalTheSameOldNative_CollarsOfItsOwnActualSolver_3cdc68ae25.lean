import C30RSeatSpin.OriginalPhysicalTheActualLateOldSolutionsMaintainTheSameRawCollarsInTheirNamedCofinalBook
import C30RTod5TheNativeOldFixedInnerAndOuterRimConsumersReadTheSameNamedHeightsWithoutOpeningTheGlobalSolverBookR3
import C30RTod5TheSameFixedPhysicalOldEndOfTheActualFiniteRosterPaysBothTheInstalledAndRetainedPowerPricesWithoutAnotherChoiceR4
import C30RTod5TheActualOldMaximalSolutionKeepsTheSamePhysicalEndRadiusCapAndSwitchOnEveryLateOriginalDoubleR3
import C30RTod5TheSameChosenOldPhysicalCofinalHeightsHaveTheirActualHarmonicFarAnnulusBoundInTheirUnchangedNormalization
import C30RTod5TheOneChosenPhysicalInnerCapOnEveryLateSolvedOldDoublePaysOneUniformRetainedHeightBoundAndTheCorrectExtremeGrowthR7

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci Tod3.Recovery Tod3.StationaryTransform Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff NNReal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]


set_option maxHeartbeats 0 in
/-- From this already chosen original solved book and its own
cofinal compact solutions, obtain its global smooth uncut old
maximal section and the original unit normal. The reference
rims lie on each of the same counted physical ends. The AF
annular heights and the inner power heights use exactly the
same functions as the pointwise maximal limiting process. -/
theorem c30rTod2_the_same_marked_native_old_solved_book_pays_one_uncut_actual_maximal_graph_with_its_raw_material_log_collars
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel)(τ:ℝ)
    (solved:C30RTod2NamedActualOldSolverBookWithItsLiteralRawCollars H core z₀ τ):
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
        C30RTod2LiteralRawCollarsOnTheirActualClockRoster R D old e ∧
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
              ∀p,
                let v:=c30rNativeHeight H w p
                let y:=c30rModelCenter H p
                let G:=c30rSourceMetric N p
                let z:=c30rHeightPoint v y
                let m:=(σ p).val
                let N₀:=(Real.sqrt (stationaryGraphPressure G (c30rHeightSlope v) z))⁻¹
                let n:=mfderiv STModel STModel (c30rSourceRoom N p) z (stationaryGraphNormalCoord G (c30rHeightSlope v) z)
                H.g m n n= -1 ∧
                (∀e:SpaceModel,H.g m n (mfderiv CutModel STModel (c30rLocalGraphInSpacetime N p v) y e)=0) ∧
                -H.g m n (H.T m)=N₀ ∧ 0<N₀:=by
  classical
  unfold C30RTod2NamedActualOldSolverBookWithItsLiteralRawCollars at solved
  letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ (C30RBase H):=H.actualOrbitIsManifold
  letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
  obtain ⟨Qe,adm,R,oe,ae,be,te,lip,d0,fin,P,D,old,e,U,J₀,C,N,T,eAF,k,r,B,a,L,κ,p₀,j₀,
    raw,phys,strong,tS,tRead,tf,rp,AF,rad,na,nm,ne,nb,nt,ni,src,rd,logs,zeroN,innerGerm,rooms,depth,late,dom,
    X,phase,G,kp,owns,cancel,own,ins,out,polar,h,z,zD,early,Kc,qi,calm,oldSolved⟩:=
    solved
  let I:=edgeComponents R.sectionSet
  let Y(i:I):=↥i.val
  let Idx:=Option I
  let Ang:=C30RTod5SharpRimAngle Y
  let Nov:=C30RTod5SharpRimVectorModel (I:=I)
  let Q:=C30RBase H
  letI:Finite I:=fin
  letI:Fintype Idx:=Fintype.ofFinite Idx
  letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
  letI(i:I):ChartedSpace (ℝ×ℝ) (Y i):=B.ch (some i)
  letI:ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Ang none):=B.ch none
  have parts:=H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed
  letI cp(i:I):CompactSpace (Y i):=by
    obtain ⟨x,hx⟩:=i.property
    exact isCompact_iff_compactSpace.mp (hx ▸ ((parts.2.1 x).2.1))
  let q₀:=H.actualOrbitProjection ⟨H.selectedEnd.ι z.val,zD⟩
  let b(n:ℕ)(i:Idx):ℝ:=max (C.start i) (max (B.base i) (a i))+(n:ℝ)+1
  let c(n:ℕ)(i:Idx):ℝ:=b n i+1+Real.log 8+1
  have apart:Pairwise (Disjoint on (fun i:Idx=>(B.log i).source)):=by
    intro i j hij
    change Disjoint (B.log i).source (B.log j).source
    rw [←rooms i,←rooms j]
    exact C.separate i j hij
  obtain ⟨m,f,sol,zeroF,compact⟩:=
    c30rTod5_the_same_exact_cap_and_switch_maximal_heights_are_uniformly_bounded_on_every_fixed_original_compact_and_keep_their_literal_graphs
      N Qe C B a L κ G dom p₀ j₀ z zD calm oldSolved
  let K(n:ℕ):Set Q:=c30rTod5SameOriginalCut B.log (c (n+m))
  have inK(A:Set Q)(Ac:IsCompact A):∀ᶠ n in atTop,A⊆K n:=by
    have j:∀ᶠ n in atTop,∃V:Set Q,IsOpen V ∧ A⊆V ∧ V⊆K n ∧
         ∀q∈V,∀i,q∈(B.log i).source→(B.log i q).1<b (n+m) i:=
      (tendsto_add_atTop_nat m).eventually (dom.2 A Ac)
    exact j.mono (fun _ h => h.elim (fun _ t => Set.Subset.trans t.2.1 t.2.2.1))
  have physical (i:I):
      EveryTrueOldClosedTransitionPointOfTheChosenPhysicalCapPaysTheSameFiveSolverTests N Qe B i (κ i)
        (1:ℝ) (1/2:ℝ) (decide (κ i=0)) (X i) ∧
      EachActualOldRetainedPointInAnOriginalRegisteredEndHasBothSignedSolverPressuresAndCurvatures
        N Qe B.log (some i) (1:ℝ) (1/2:ℝ) (decide (κ i=0)) := by
    exact c30rTod5_at_one_the_actual_fixed_physical_old_book_of_this_finite_roster_pays_its_two_true_power_test_receipts
      adm N Qe (ne.trans ae) (nb.trans be) (nt.trans te) R P i (D i) (e i) (old:=old) (U i) (J₀ i)
      (a (some i)) (κ i) B (logs i).1 (logs i).2.symm (zeroN i) C rooms depth (X i) (phase i) (own i)
  have inner:=
    c30rTod5_each_same_actual_old_inner_height_has_a_fixed_reference_and_its_uniform_end_power_bound_on_the_whole_retained_cut
      N Qe C B a L κ (fun i=>(kp i).1) p₀ j₀ q₀ calm m f rooms depth apart X G cancel ins physical sol compact
  have far:=
    c30rTod5_the_same_selected_old_cofinal_height_is_uniform_in_its_original_harmonic_asymptotic_annuli
      N Qe C B a L k eAF r rp AF rad src rd κ p₀ j₀ q₀ calm m f polar.1 polar.2 (rooms none) (depth none) apart G
      (fun s y=>(out s y).2.1) sol compact
  obtain ⟨O,Oo,ret,native⟩:=
    c30rTod5_all_late_actual_old_solutions_keep_the_one_open_positive_page_its_true_future_anchor_and_its_own_literal_cut_and_height
      N Qe C B a L κ p₀ j₀ q₀ calm m f dom G sol
  let ε:ℕ→ℝ:=fun n=>c30rTod5OriginalRatioScale true (c (n+m) none)
  have wide:Tendsto ε atTop atTop:=by
    rw [tendsto_atTop]
    intro target
    let g:=Real.log (3*max target 1)
    obtain ⟨j,hj⟩:=exists_nat_gt
      (g-max (C.start (none:Idx)) (max (B.base none) (a none))-1)
    filter_upwards [eventually_ge_atTop j] with n nj
    have jn:(j:ℝ)≤((n+m:ℕ):ℝ):=Nat.cast_le.mpr (nj.trans (Nat.le_add_right n m))
    have leB:g<b (n+m) none:=by dsimp only [b];linarith only [hj,jn]
    have leC:g≤c (n+m) none:=by
      have nn:=Real.log_nonneg (by norm_num:(1:ℝ)≤8)
      dsimp only [c]
      linarith only [leB,nn]
    change target≤Real.exp (c (n+m) none)/3
    have gg:0<3*max target 1:=mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_right _ _))
    have z:Real.exp g=3*max target 1:=Real.exp_log gg
    apply (le_div_iff₀ (by norm_num:0<(3:ℝ))).mpr
    calc
      target*3≤3*max target 1:=by
        rw [mul_comm target 3]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
      _=Real.exp g:=z.symm
      _≤Real.exp (c (n+m) none):=Real.exp_le_exp.mpr leC
  let PPage(n:ℕ):Type uM:=C30RTod5TheSameOldRetainedPageWithItsLiteralOriginalCutAndDouble N Qe q₀ (f n) (O n)
  let angle(n:ℕ)(V:PPage n)(q:Q):ℝ:=C30RTod5TheActualRetainedOldPageNativeTimeAngle V q
  have measured (i:Idx) :
      C30RTod5FixedMeasuredRimAnglesOfOneNativeOldSolvedSequence N Qe q₀ f O (B.log i) := by
    cases i with
    | none =>
      letI:CompactSpace (Ang (none:Idx)):=inferInstanceAs (CompactSpace (ULift ActualEndUnitSphere))
      have dep:ContMDiffOn CutModel RModel ∞ (fun q:Q=>(B.log none q).1) (B.log none).source:=
        contMDiff_fst.comp_contMDiffOn (B.logSmooth none)
      have read:∀q∈(B.log none).source,(B.log none q).1=Real.log ‖k q‖:=by
        intro q hq
        rw [rd q]
        exact (rad q (src ▸ hq)).1
      exact c30rTod5_the_fixed_true_harmonic_outer_rims_of_this_exact_old_sequence_are_paid_by_its_own_harmonic_height_and_original_time
        N Qe T tRead tS tf k eAF r rp AF (B.log none) (B.base none) src read (B.target none) dep
        q₀ f O K ret inK ε wide far
    | some i =>
      obtain ⟨s₀,B₀,_,paid⟩:=inner i
      exact c30rTod5_the_fixed_inner_rim_angles_of_this_exact_old_sequence_are_paid_from_its_same_already_chosen_physical_reader_and_true_height
        adm N Qe T tRead tS tf R P i (D i) (e i) old (U i) (B.ch (some i)) (logs i).2
        (a (some i)) (κ i) (kp i).2 (J₀ i) (B.log (some i)) (logs i).1 (zeroN i) (innerGerm i)
        q₀ f O K ret inK ⟨s₀,B₀,paid⟩ (X i) (phase i) (B.angle (some i)) (own i)
  have wall:∀(i:Idx)(x:ℝ),∃s J:ℝ,x<s ∧
      ∀ᶠ n in atTop,∀V:PPage n,∀y:Ang i,(s,y)∈(B.log i).target→angle n V ((B.log i).symm (s,y))≤J:=by
    intro i x
    obtain ⟨s,J,xs,_,bound⟩:=measured i x
    exact ⟨s,J,xs,bound.mono (fun n h V y _=>h V y)⟩
  have rims:=
    c30rTod5_the_finitely_many_actual_retained_comparison_rims_bound_one_true_compact_old_core_around_every_original_point
      C B.log rooms depth PPage angle wall
  have full:=
    c30rTod5_the_original_old_graph_is_the_single_global_maximal_limit_of_its_actual_native_cut_sequence_once_its_true_fixed_rims_are_paid
      N Qe T tRead tS tf B.log q₀ f O ret native compact rims
  exact ⟨Qe,adm,R,oe,ae,be,te,lip,d0,fin,P,D,old,e,U,J₀,C,N,T,eAF,k,r,B,a,L,κ,p₀,j₀,
    raw,phys,strong,tS,tRead,tf,rp,AF,rad,na,nm,ne,nb,nt,ni,src,rd,logs,zeroN,innerGerm,rooms,depth,late,dom,
    X,phase,G,kp,owns,cancel,own,ins,out,polar,h,z,zD,early,Kc,qi,calm,m,f,sol,zeroF,compact,far,inner,full⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_same_marked_native_old_solved_book_pays_one_uncut_actual_maximal_graph_with_its_raw_material_log_collars
