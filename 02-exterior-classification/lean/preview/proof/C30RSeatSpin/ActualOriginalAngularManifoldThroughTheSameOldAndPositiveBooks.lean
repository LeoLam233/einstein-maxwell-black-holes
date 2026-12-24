import C30RTod6TheBareOriginalUnitExteriorCarriesOneSolvedOldBookAndEveryRealPositiveCofinalFillingWithItsOwnMaterialFiniteEndPrices
import C30RTod5TheSameNamedActualOldSolverBookKeepsItsExistingOriginalAngularManifoldEvidence
-- No angular room is reselected: each bridge carries the manifold proof from the same original chosen B.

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
theorem c30rTod2_the_same_native_old_solved_book_pays_its_uncut_maximal_limit_with_its_literal_collars_and_angular_manifold
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel)(τ:ℝ)
    (solved:C30RTod2NamedActualOldSolverBookWithItsLiteralRawCollarsAndAngularManifold H core z₀ τ):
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
        (letI:=B.ch;∀i:Idx,IsManifold 𝓘(ℝ,Nov i) ∞ (Ang i)) ∧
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
  unfold C30RTod2NamedActualOldSolverBookWithItsLiteralRawCollarsAndAngularManifold at solved
  letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ (C30RBase H):=H.actualOrbitIsManifold
  letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
  obtain ⟨Qe,adm,R,oe,ae,be,te,lip,d0,fin,P,D,old,e,U,J₀,C,N,T,eAF,k,r,B,a,L,κ,p₀,j₀,
    raw,phys,strong,tS,tRead,tf,rp,AF,rad,na,nm,ne,nb,nt,ni,src,rd,logs,zeroN,innerGerm,rooms,depth,late,oldMan,dom,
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
    raw,phys,strong,tS,tRead,tf,rp,AF,rad,na,nm,ne,nb,nt,ni,src,rd,logs,zeroN,innerGerm,rooms,depth,late,oldMan,dom,
    X,phase,G,kp,owns,cancel,own,ins,out,polar,h,z,zD,early,Kc,qi,calm,m,f,sol,zeroF,compact,far,inner,full⟩

end
end EMClassification.Tod4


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

def C30RTod2PhysicalUncutOldLimitBookWithItsUnitADMJacobiRawCollarsAndAngularManifold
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
        (letI:=B.ch;∀i:Idx,IsManifold 𝓘(ℝ,Nov i) ∞ (Ang i)) ∧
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
              ∃ K : RestMassActualOneGraphNativeADMBook H τ N w k,K.hasNativeWindows

theorem c30rTod2_the_same_selected_old_book_preserves_its_original_collars_and_angular_manifold_through_its_native_unit_ADM_Jacobi_limit
    (H : ClassificationInput (M:=M) (S:=S)) (core : H.OriginalMarkedCofinalCore) (z₀ : H.FarLabel) (τ : ℝ)
    (unit : ∀(N : RestActualOriginalPhysicalEndReceipt H τ),N.a=1)
    (solved : C30RTod2NamedActualOldSolverBookWithItsLiteralRawCollarsAndAngularManifold H core z₀ τ) :
    C30RTod2PhysicalUncutOldLimitBookWithItsUnitADMJacobiRawCollarsAndAngularManifold H core z₀ τ := by
  letI := H.actualOrbitChartedSpace
  letI := H.actualOrbitIsManifold
  letI : Fact (Module.finrank ℝ SpaceModel=2+1) := ⟨finrank_euclideanSpace_fin⟩
  have book:=c30rTod2_the_same_native_old_solved_book_pays_its_uncut_maximal_limit_with_its_literal_collars_and_angular_manifold H core z₀ τ solved
  obtain ⟨Qe,adm,R,oe,ae,be,te,lip,d0,fin,P,D,old,e,U,J₀,C,N,T,eAF,k,r,B,a,L,κ,p₀,j₀,
    raw,phys,strong,tS,tRead,tf,rp,AF,rad,na,nm,ne,nb,nt,ni,src,rd,logs,zeroN,innerGerm,rooms,depth,late,oldMan,dom,
    X,phase,G,kp,owns,cancel,own,ins,out,polar,h,z,zD,early,Kc,qi,calm,m,f,sol,zeroF,compact,far,inner,full⟩ := book
  letI : Finite (edgeComponents R.sectionSet) := fin
  obtain ⟨sub,w,σ,subm,ws,wzero,σS,graphs,geom⟩ := full
  obtain ⟨R₀,Rr,RP,RD,KT,Et,kF,kI,events⟩ := AF
  have AF : C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF r :=
    ⟨R₀,Rr,RP,RD,KT,Et,kF,kI,events⟩
  obtain ⟨r₀,_,A,A0,bound,_,_⟩ :=
    c30rTod5_the_same_uncut_old_cofinal_limit_is_bounded_in_its_own_harmonic_cartesian_chart_and_linearly_small_after_true_outer_rescaling
      N C B a L m dom k eAF R₀ r KT Et src f sub subm w (fun q=>(graphs q).2.2.1) far
  have height (x : SpaceModel) (hx : x∈k.target) (deep : r₀<‖x‖) : |w (k.symm x)|≤A :=
    bound (k.symm x) (k.map_target hx) (by simpa only [k.right_inv hx] using deep)
  have ka :=
    c30rTod5_the_same_actual_uncut_old_maximal_section_and_its_own_solved_harmonic_end_produce_the_native_ADM_and_Jacobi_book_without_external_height_jets
      N Qe (unit N) k r eAF AF T tRead w r₀ A A0 height ws (fun q=>(graphs q).2.2.2)
  exact ⟨Qe,adm,R,oe,ae,be,te,lip,d0,fin,P,D,old,e,U,J₀,C,N,T,eAF,k,r,B,a,L,κ,p₀,j₀,
    raw,unit N,phys,strong,tS,tRead,tf,rp,AF,rad,na,nm,ne,nb,nt,ni,src,rd,logs,zeroN,innerGerm,rooms,depth,late,oldMan,dom,
    X,phase,G,kp,owns,cancel,own,ins,out,polar,h,z,zD,early,Kc,qi,calm,m,f,sol,zeroF,compact,far,inner,
    sub,w,σ,subm,ws,wzero,σS,graphs,geom,ka⟩

theorem c30rTod2_the_bare_physical_DOC_owns_its_unit_old_Jacobi_book_raw_collars_and_actual_angular_manifold
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel)(τ:ℝ) :
    ∃(Q₀:ActualNormalizedErnstPotentials H)(D:RestActualOriginalPhysicalEndReceipt H τ),
      D.orientation=Q₀.o ∧ D.electric=Q₀.a ∧ D.magnetic=Q₀.b ∧ D.twist=Q₀.ψ ∧
      let H' := knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)
      H'.g=H.g ∧ H'.F=H.F ∧ H'.T=(fun x=>D.a⁻¹ • H.T x) ∧
      H'.selectedEnd.ι=H.selectedEnd.ι ∧ H'.cut.inclusion=H.cut.inclusion ∧ H'.endCount=H.endCount ∧ H'.outside=H.outside ∧
      NormalizesAtEnd H' 1 ∧
      (∀τ' (D':RestActualOriginalPhysicalEndReceipt H' τ'),D'.a=1) ∧
      C30RTod2PhysicalUncutOldLimitBookWithItsUnitADMJacobiRawCollarsAndAngularManifold H'
        (show H'.OriginalMarkedCofinalCore from core) (show H'.FarLabel from z₀) τ := by
  obtain ⟨Q₀,D,oe,ea,eb,et,⟨p,pp,lip⟩,_⟩:=
    the_bare_original_input_produces_one_canonical_Ernst_and_one_actual_ADM_receipt_writing_the_same_three_original_fields_and_clock H τ
  let H' := knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)
  obtain ⟨gg,ff,tt,far,cut,cnt,doc,_⟩:=
    kn_actual_THE_original_selected_end_original_cut_entire_original_metric_and_entire_original_Maxwell_field_are_unchanged_in_the_normalized_input
      H D.a⁻¹ (inv_pos.mpr D.a0)
  obtain ⟨one,every⟩:=
    the_same_original_ADM_clock_is_already_unit_for_every_true_receipt_of_its_exact_retimed_physical_input H τ D p pp lip
  let core' : H'.OriginalMarkedCofinalCore:=core
  let z' : H'.FarLabel:=z₀
  have solved:=c30rTod2_the_bare_original_late_compact_solutions_retain_their_same_raw_collars_and_existing_original_angular_manifold
    H' core' z' τ
  exact ⟨Q₀,D,oe,ea,eb,et,gg,ff,tt,far,cut,cnt,doc,one,every,
    c30rTod2_the_same_selected_old_book_preserves_its_original_collars_and_angular_manifold_through_its_native_unit_ADM_Jacobi_limit H' core' z' τ (fun N=>every τ N) solved⟩

end
end EMClassification.Tod4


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

def C30RTod2UnitUncutOldJacobiBookWithItsOriginalInnerTracesAndAngularManifold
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
        (letI:=B.ch;∀i:Idx,IsManifold 𝓘(ℝ,Nov i) ∞ (Ang i)) ∧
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
theorem c30rTod2_the_unit_uncut_Jacobi_book_keeps_its_angular_manifold_and_pays_its_original_inner_traces
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel)(τ:ℝ)
    (book:C30RTod2PhysicalUncutOldLimitBookWithItsUnitADMJacobiRawCollarsAndAngularManifold H core z₀ τ):
    C30RTod2UnitUncutOldJacobiBookWithItsOriginalInnerTracesAndAngularManifold H core z₀ τ:=by
  classical
  let Q:=C30RBase H
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
  obtain ⟨Qe,adm,R,oe,ae,be,te,lip,d0,fin,P,D,old,e,U,J₀,C,N,T,eAF,k,r,B,a,L,κ,p₀,j₀,
    raw,unit,phys,strong,tS,tRead,tf,rp,AF,rad,na,nm,ne,nb,nt,ni,src,rd,logs,zeroN,innerGerm,rooms,depth,late,oldMan,dom,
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
    raw,unit,phys,strong,tS,tRead,tf,rp,AF,rad,na,nm,ne,nb,nt,ni,src,rd,logs,zeroN,innerGerm,rooms,depth,late,oldMan,dom,
    X,phase,G,kp,owns,cancel,own,ins,out,polar,h,z,zD,early,Kc,qi,calm,m,f,sol,zeroF,compact,far,inner,
    sub,w,σ,subm,ws,wzero,σS,graphs,geom,K,tag,trace⟩

end
end EMClassification.Tod4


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

def C30RTod2UnitOldBookWithItsAngularManifoldAndCanonicalDeformation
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
        (letI:=B.ch;∀i:Idx,IsManifold 𝓘(ℝ,Nov i) ∞ (Ang i)) ∧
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


theorem c30rTod2_the_selected_unit_book_keeps_its_angular_manifold_through_the_true_mass_and_deformation_price
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel)(τ:ℝ)
    (book:C30RTod2UnitUncutOldJacobiBookWithItsOriginalInnerTracesAndAngularManifold H core z₀ τ) :
    C30RTod2UnitOldBookWithItsAngularManifoldAndCanonicalDeformation H core z₀ τ := by
  classical
  let Q:=OrbitSpace H.flow H.outside
  letI : ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  letI : Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
  obtain ⟨Qe,adm,R,oe,ae,be,te,lip,d0,fin,P,D,old,e,U,J₀,C,N,T,eAF,k,r,B,a,L,κ,p₀,j₀,
    raw,unit,phys,strong,tS,tRead,tf,rp,AF,rad,na,nm,ne,nb,nt,ni,src,rd,logs,zeroN,innerGerm,rooms,depth,late,oldMan,dom,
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
    raw,unit,phys,strong,tS,tRead,tf,rp,AF,rad,na,nm,ne,nb,nt,ni,src,rd,logs,zeroN,innerGerm,rooms,depth,late,oldMan,dom,
    X,phase,G,kp,owns,cancel,own,ins,out,polar,h,z,zD,early,Kc,qi,calm,m,f,sol,zeroF,compact,far,inner,
    sub,w,σ,subm,ws,wzero,σS,graphs,geom,K,tag,trace,mass,inh,bound,deform⟩

theorem c30rTod2_the_bare_original_exterior_pays_its_true_mass_and_original_angular_manifold_in_its_unit_deformation
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel)(τ:ℝ) :
    ∃(Q₀:ActualNormalizedErnstPotentials H)(D:RestActualOriginalPhysicalEndReceipt H τ),
      D.orientation=Q₀.o ∧ D.electric=Q₀.a ∧ D.magnetic=Q₀.b ∧ D.twist=Q₀.ψ ∧
      let H' := knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)
      H'.g=H.g ∧ H'.F=H.F ∧ H'.T=(fun x=>D.a⁻¹ • H.T x) ∧
      H'.selectedEnd.ι=H.selectedEnd.ι ∧ H'.cut.inclusion=H.cut.inclusion ∧ H'.endCount=H.endCount ∧ H'.outside=H.outside ∧
      NormalizesAtEnd H' 1 ∧
      (∀τ' (D':RestActualOriginalPhysicalEndReceipt H' τ'),D'.a=1) ∧
      C30RTod2UnitOldBookWithItsAngularManifoldAndCanonicalDeformation H'
        (show H'.OriginalMarkedCofinalCore from core) (show H'.FarLabel from z₀) τ := by
  obtain ⟨Q₀,D,oe,ea,eb,et,gg,ff,tt,far,cut,cnt,doc,one,every,book⟩:=
    c30rTod2_the_bare_physical_DOC_owns_its_unit_old_Jacobi_book_raw_collars_and_actual_angular_manifold H core z₀ τ
  let H' := knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)
  let core' : H'.OriginalMarkedCofinalCore:=core
  let z' : H'.FarLabel:=z₀
  have traced := c30rTod2_the_unit_uncut_Jacobi_book_keeps_its_angular_manifold_and_pays_its_original_inner_traces H' core' z' τ book
  exact ⟨Q₀,D,oe,ea,eb,et,gg,ff,tt,far,cut,cnt,doc,one,every,
    c30rTod2_the_selected_unit_book_keeps_its_angular_manifold_through_the_true_mass_and_deformation_price
      H' core' z' τ traced⟩

end
end EMClassification.Tod4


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

def C30RTod2TheActualSolvedOldBookAndEveryCofinalSharpBandKeepTheOriginalAngularManifold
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
        (letI:=B.ch;∀i:Idx,IsManifold 𝓘(ℝ,Nov i) ∞ (Ang i)) ∧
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
        (letI:Fintype I:=Fintype.ofFinite I
         ∀ δ:ℝ,0<δ→δ≤1→C30RTod6TheActualPhysicalCofinalBandAndItsFiniteEndPricesUseTheSingleGivenOriginalCapAndErnstClock R N Qe D J₀ C B a L κ X phase G p₀ j₀ δ) ∧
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


/-- The positive families are registered to the same original marked clocks, Ernst fields, and solved unit-clock old graph. Joint continuity of the original angular motion and the bound on f come from that book, not from extra analytical assumptions. -/
theorem c30rTod2_the_same_original_unit_old_book_generates_every_positive_filling_band_and_preserves_its_actual_angular_manifold
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel)(τ:ℝ)
    (book:C30RTod2UnitOldBookWithItsAngularManifoldAndCanonicalDeformation H core z₀ τ) :
    C30RTod2TheActualSolvedOldBookAndEveryCofinalSharpBandKeepTheOriginalAngularManifold H core z₀ τ:=by
  classical
  let Q:=OrbitSpace H.flow H.outside
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
  obtain ⟨Qe,adm,R,oe,ae,be,te,lip,d0,fin,P,D,old,e,U,J₀,C,N,T,eAF,k,r,B,a,L,κ,p₀,j₀,
    raw,unit,phys,strong,tS,tRead,tf,rp,AF,rad,na,nm,ne,nb,nt,ni,src,rd,logs,zeroN,innerGerm,rooms,depth,late,oldMan,dom,
    X,phase,G,kp,owns,cancel,own,ins,out,polar,solved⟩:=book
  let I:=edgeComponents R.sectionSet
  let Y(i:I):=↥i.val
  let Idx:=Option I
  let Ang:=C30RTod5SharpRimAngle Y
  let Nov:=C30RTod5SharpRimVectorModel (I:=I)
  letI:Finite I:=fin
  letI:Fintype I:=Fintype.ofFinite I
  letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
  letI(i:I):ChartedSpace (ℝ×ℝ) (Y i):=B.ch (some i)
  refine ⟨Qe,adm,R,oe,ae,be,te,lip,d0,fin,P,D,old,e,U,J₀,C,N,T,eAF,k,r,B,a,L,κ,p₀,j₀,
    raw,unit,phys,strong,tS,tRead,tf,rp,AF,rad,na,nm,ne,nb,nt,ni,src,rd,logs,zeroN,innerGerm,rooms,depth,late,oldMan,dom,
    X,phase,G,kp,owns,cancel,own,ins,out,polar,?_,solved⟩
  intro δ dp d1
  obtain ⟨h,z,zD,early,Kc,qi,calm,m,f,sol,zeroF,compact,far,inner,sub,w,σ,subm,ws,wzero,σS,graphs,geom,K,tag,trace,mass,inh,bound,deform⟩:=solved
  have pc (i:I):Continuous (fun v:ℝ×Y i=>(D i).P.eval v.1 v.2):=by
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
  have gap(q:Q):c30rOriginalF H (N.product (0,q)).val<1:=(deform _ (N.product (0,q)).property).1
  let p:=H.actualOrbitProjection ⟨H.selectedEnd.ι z.val,zD⟩
  let ang:Ang none:=ULift.up (eAF p).2
  exact c30rTod6_the_same_fixed_original_cap_roster_generates_its_physical_cofinal_fillings_with_every_genuine_positive_end_height_and_material_clock_on_their_common_Ernst_trace R adm N Qe unit P D old C e U J₀ T tS tRead k eAF r rp AF rad B a L ang
    src rd logs rooms depth (fun i=>(kp i).2) zeroN innerGerm strong pc ae be te tf X G ins out polar gap κ (fun i=>(kp i).1) ne nb nt phase owns own p₀ j₀ δ dp d1

theorem c30rTod2_the_bare_physical_exterior_carries_its_real_unit_old_book_and_every_positive_filling_band_on_its_one_actual_angular_manifold
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel)(τ:ℝ) :
    ∃(Q₀:ActualNormalizedErnstPotentials H)(D:RestActualOriginalPhysicalEndReceipt H τ),
      D.orientation=Q₀.o ∧ D.electric=Q₀.a ∧ D.magnetic=Q₀.b ∧ D.twist=Q₀.ψ ∧
      let H' := knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)
      H'.g=H.g ∧ H'.F=H.F ∧ H'.T=(fun x=>D.a⁻¹ • H.T x) ∧
      H'.selectedEnd.ι=H.selectedEnd.ι ∧ H'.cut.inclusion=H.cut.inclusion ∧ H'.endCount=H.endCount ∧ H'.outside=H.outside ∧
      NormalizesAtEnd H' 1 ∧
      (∀τ' (D':RestActualOriginalPhysicalEndReceipt H' τ'),D'.a=1) ∧
      C30RTod2TheActualSolvedOldBookAndEveryCofinalSharpBandKeepTheOriginalAngularManifold H'
        (show H'.OriginalMarkedCofinalCore from core) (show H'.FarLabel from z₀) τ :=by
  obtain ⟨Q₀,D,oe,ea,eb,et,gg,ff,tt,far,cut,cnt,doc,one,every,old⟩:=
    c30rTod2_the_bare_original_exterior_pays_its_true_mass_and_original_angular_manifold_in_its_unit_deformation H core z₀ τ
  let H':=knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)
  let core':H'.OriginalMarkedCofinalCore:=core
  let z':H'.FarLabel:=z₀
  exact ⟨Q₀,D,oe,ea,eb,et,gg,ff,tt,far,cut,cnt,doc,one,every,c30rTod2_the_same_original_unit_old_book_generates_every_positive_filling_band_and_preserves_its_actual_angular_manifold H' core' z' τ old⟩
end
end EMClassification.Tod4


#print axioms EMClassification.Tod4.c30rTod2_the_bare_physical_exterior_carries_its_real_unit_old_book_and_every_positive_filling_band_on_its_one_actual_angular_manifold
#print axioms EMClassification.Tod4.c30rTod2_the_same_original_unit_old_book_generates_every_positive_filling_band_and_preserves_its_actual_angular_manifold
