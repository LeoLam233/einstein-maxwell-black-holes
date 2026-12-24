import C30RTod5TheBareOriginalExteriorSolvesItsExactLatePhysicalMaximalGraphAndHasAllActualTwoWayTimelikePathsOnEachSameDoubleR2

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap TopologicalSpace
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
variable {I:Type v}[Finite I]{Y:I→Type u}[∀i,TopologicalSpace (Y i)]
local notation "Q"=>C30RBase H
local notation "Idx"=>Option I
local notation "Ω"=>(ℝ×ℝ)
local notation "V₂"=>EuclideanSpace ℝ (Fin 2)
local notation "I₂"=>𝓘(ℝ,Ω)
local notation "Iₙ"=>𝓘(ℝ,V₂)
local notation "Ang"=>C30RTod5SharpRimAngle Y
local notation "Nov"=>C30RTod5SharpRimVectorModel (I:=I)
local notation "Aw"=>(Σ i:Idx,Ang i)
local notation "S₁"=>({(1:ℝ)}:Set ℝ)

/-- An actual solved old graph on the signed double of its original
cut. The normalized graph is read in the very atlas which writes
the unchanged physical core and each installed true terminal. -/
def C30RTod5TheActualOldSolvedPhysicalCutRetainsEachPowerBarrierOnItsOwnExactCapAndSwitchScale
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (B:letI:=H.actualOrbitChartedSpace;C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(b c:Idx→ℝ)
    (κ:I→ℝ)(G:letI : ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace;letI:=B.ch;C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang)
    (old:Bool×Q)(terminal:Aw)(q₀:Q):Prop :=
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:Fintype Idx:=Fintype.ofFinite Idx
  letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
  let K:=c30rTod5SameOriginalCut B.log c
  ∃ (φ:Idx→ℝ→ℝ)(p:Idx→OpenPartialHomeomorph ℝ ℝ)
    (X:C30RTod5SamePhysicalCutRadius B.log c φ)
    (A:ActualFillingOriginalInteriorAndTerminalCharts (X.radius∘(Subtype.val:K→Q)) Q Aw Ω)
    (R:C30RTod5ActualSameTruncationShellRoster A L Idx)
    (P:C30RTod5OriginalAngularCapSeed R S₁)
    (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R S₁)
    (inK:q₀∈K),
    (∀i,Continuous (φ i) ∧ StrictAnti (φ i) ∧ φ i (c i)=0 ∧ φ i (b i)=1 ∧
      (p i).source=Ioi (b i) ∧ ∀x,p i x=φ i x) ∧
    (∀i,R.lo i=P.gapUnits i*(if c30rTod5IsOriginalAFLabel i then P.scale i else P.scale i/4) ∧
      R.hi i=P.gapUnits i*(if c30rTod5IsOriginalAFLabel i then 2*P.scale i else 3*P.scale i/4)) ∧
    (∀i s,p i s=P.gapUnits i*(if c30rTod5IsOriginalAFLabel i then Real.exp (c i)-Real.exp s else
      Real.exp (-s)-Real.exp (-(c i)))) ∧
    R.label=Sigma.fst ∧ (∀i,R.side i=Subtype.val ⁻¹' (B.log i).source) ∧
    (∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart B.log p B.angle j).source) ∧
    (∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart B.log p B.angle j q.val) ∧
    (∀i,P.kind i=(i.elim .asymptoticallyFlat (fun j=>if κ j=0 then .degenerate else .nondegenerate)) ∧
      P.κ i=i.elim 0 κ ∧
      P.scale i=c30rTod5OriginalRatioScale (c30rTod5IsOriginalAFLabel i) (c i) ∧
      P.gapUnits i=(c30rTod5PhysicalDepthGap (c30rTod5IsOriginalAFLabel i) (c i) (b i))⁻¹ ∧
      P.timeUnits i=(if c30rTod5IsOriginalAFLabel i then N.a else 1)) ∧
    (∀j z,P.Γ j z=G.capGamma B.angle j z ∧ P.γ j z=G.capScreen B.angle j z ∧
      P.Y j z=G.capY B.angle j z ∧ P.W j z=G.capW B.angle j z) ∧
    W.model=P.producesIntrinsicCaps.writtenModel ∧
    (∀i,
      let g := (c30rTod5PhysicalDepthGap (c30rTod5IsOriginalAFLabel i) (c i) (b i))⁻¹
      let ε := c30rTod5OriginalRatioScale (c30rTod5IsOriginalAFLabel i) (c i)
      R.hiOpen i=g*(if c30rTod5IsOriginalAFLabel i then 5*ε/2 else ε)) ∧
    let d:K→ℝ:=X.radius∘Subtype.val
    let D:=ActualFillingDouble d
    let C:=A.closedWrittenDoubleCover.repackNative L
    letI:ChartedSpace SpaceModel D:=C.sameChartedSpace d
    let Z:=W.actualWholePhysicalFill old terminal
    (∀q:K,(∀i,q.val∈(B.log i).source→(B.log i q.val).1<b i)→q∉R.baseClosed) ∧
    (∀q:K,q∉R.baseClosed→∀j p,q.val∈(extChartAt CutModel p).source→
      let x:=actualFillingDoubleIncl d j q
      let i:C30RTod5SignedFillIndex H Aw:=.inl (j,p)
      x∈(C.chart i).source ∧ C.chart i x=(extChartAt CutModel p) q.val ∧
      ∀s:ℝ,Z.actualTensor 1 i (C.chart i x)=
        c30rGSharpFromOriginal N Qe p 1 (actualAxisRepack.symm (s,(extChartAt CutModel p) q.val))) ∧
    ∃ (j:D→C30RTod5SignedFillIndex H Aw)(J:∀x,x∈(C.chart (j x)).source),
      let A' := ((Z.originalReferenceBookWithin W.one).asPrescribedStationaryCoordinateBook j J).ownSpatialAtlas
      ∃ (F':C30RTod5ActualSameFillingSharpFamily A') (u:D→ᵇℝ),
        C30RTod5ActualNormalizedSharpZero F' (actualFillingDoubleIncl d true ⟨q₀,inK⟩) 1 u ∧
        (∀ x,A'.chart x=C.chart (j x)) ∧
        (∀ (q:K) (s:Bool),0<d q→j (actualFillingDoubleIncl d s q)=.inl (s,q.val)) ∧
        (∀ x y,F'.G 1 x y=Z.actualTensor 1 (j x) y) ∧
        ∃ D' : ActualFillingNativeADMAtlas A',
          (∀ x y,D'.metricAt 1 x (actualFillingNativeADMRead x y)=F'.G 1 x y) ∧
          (∀ t x y,y∈(A'.chart x).target→((D'.metricAt t x (actualFillingNativeADMRead x y))⁻¹) 0 0<0) ∧
          (∀ x y,y∈(A'.chart x).target→∀ i:Ix3,((D'.metricAt 0 x (actualFillingNativeADMRead x y))⁻¹) i.succ 0=0) ∧
          (∀ t x y,y∈(A'.chart x).target→∃ L:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
            ∀ a b,actualFillingPair4 (D'.metricAt t x (actualFillingNativeADMRead x y)) a b=graphMinkowskiPair (L a) (L b)) ∧
          (∀ s∈Icc (0:ℝ) 1,C30RLead14SmoothActualFilledMaximalHeight A' D' (actualFillingDoubleIncl d true ⟨q₀,inK⟩) s) ∧
          C30RTod5WholeActualTwoWayFilledPathBook A' D' (actualFillingDoubleIncl d true ⟨q₀,inK⟩)

set_option maxHeartbeats 0 in
theorem c30rTod5_the_native_old_maximal_solver_keeps_the_actual_physical_radius_and_every_cap_and_switch_field_on_each_unchanged_late_counted_double
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (Book:ActualGraphNativeLogClockCollars Q Idx)
    (B:letI:=H.actualOrbitChartedSpace;C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (a:Idx→ℝ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
    (k:OpenPartialHomeomorph Q SpaceModel)(eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(r:ℝ)
    (rp:0<r)(AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF r)
    (rad:∀q∈eAF.source,(eAF q).1=Real.log ‖k q‖ ∧ (eAF q).2.val=‖k q‖⁻¹ • k q)
    (src:letI:=H.actualOrbitChartedSpace;(B.log none).source=eAF.source)
    (reader:letI:=H.actualOrbitChartedSpace;∀q,B.log none q=((eAF q).1,ULift.up (eAF q).2))
    (domains:C30RTod5AllActualCofinalFillingDomainsAndTheirLiteralSignedSwitchScales Book B a L)
    (apart:letI:=H.actualOrbitChartedSpace;Pairwise (Disjoint on (fun i=>(B.log i).source)))
    (κ:I→ℝ)(old:Bool×Q)(terminal:Aw)(y₀:ActualEndUnitSphere):
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
    letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
    letI (i:I):ChartedSpace Ω (Y i):=B.ch (some i)
    letI:ChartedSpace V₂ (Ang none):=B.ch none
    let lift:Ang none≃ₜActualEndUnitSphere:=Homeomorph.ulift
    ContMDiff Iₙ (𝓡 2) ∞ lift→ContMDiff (𝓡 2) Iₙ ∞ lift.symm→
    (∀i,IsManifold 𝓘(ℝ,Nov i) ∞ (Ang i))→(∀i,Nonempty (Ang i))→(∀i,CompactSpace (Ang i))→
    ∀ (X:∀i:I,C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))
      (phase:∀i:I,C30RTod5ActualCommonCapAngularPhase (X i))
      (G:C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang),
      let kind:Idx→C30RTod5OriginalCapType:=fun i=>i.elim .asymptoticallyFlat (fun i=>if κ i=0 then .degenerate else .nondegenerate)
      let curv:Idx→ℝ:=fun i=>i.elim 0 κ
      (∀s y,G.Γ none s y=1 ∧ G.γ none s y=c30rTod5ActualOuterIntrinsicRoundGram (lift:Ang none→ActualEndUnitSphere) y ∧
        G.Yfield none s y=0 ∧ G.Wfield none s y=0)→
      (∀i:I,∀s y,G.Γ (some i) s y=(X i).Γ y ∧ G.γ (some i) s y=(X i).γ y ∧
        G.Yfield (some i) s y=(X i).Y y ∧ G.Wfield (some i) s y=(X i).W y)→
      C30RTod5NativeCofinalPhysicalCapsAreInstalled Book B a L N Qe G kind curv old terminal→
      (∀i:I,C30RTod5ActualMatchedInnerCapPaysOldAndActivePhysicalTests N Qe i
        (B.log (some i)) (a (some i)) (κ i) (X i) (phase i) (B.angle (some i)))→
      ∃ (h:Idx→ℝ)(z:H.FarLabel)(zD:H.selectedEnd.ι z.val∈H.outside),
        let K₀:=c30rTod5SameOriginalCut B.log h
        let q₀:=H.actualOrbitProjection ⟨H.selectedEnd.ι z.val,zD⟩
        let b (n:ℕ)(i:Idx):ℝ:=max (Book.start i) (max (B.base i) (a i))+(n:ℝ)+1
        let c (n:ℕ)(i:Idx):ℝ:=b n i+1+Real.log 8+1
        (∀i,B.base i<h i) ∧ IsCompact K₀ ∧ q₀∈K₀ ∧
        (let x:=(N.product (0,q₀)).val;H.g x (H.T x) (H.T x)<0) ∧
        ∀ᶠ n in atTop,
          C30RTod5TheActualOldSolvedPhysicalCutRetainsEachPowerBarrierOnItsOwnExactCapAndSwitchScale
            N Qe B L (b n) (c n) κ G old terminal q₀:=by
  classical
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
  letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
  letI (i:I):ChartedSpace Ω (Y i):=B.ch (some i)
  letI:ChartedSpace V₂ (Ang none):=B.ch none
  letI:Fintype Idx:=Fintype.ofFinite Idx
  intro lift lf li man ne cp X phase G kind curv out ins installed tested
  obtain ⟨R₀,af⟩:=
    c30rTod5_the_true_outer_log_head_supplies_its_actual_original_and_installed_unrotated_timelike_directions_in_all_receiving_angles
      N Qe k eAF r AF rp rad B src reader lf li
  let v:=max R₀ 1
  have vp:0<v:=zero_lt_one.trans_le (le_max_right _ _)
  let a₀:=max (a none) (max (B.base none) (Real.log v))+1
  have av:Real.log v<a₀:=((le_max_right _ _).trans (le_max_right _ _)).trans_lt (lt_add_one _)
  have ab:B.base none<a₀:=((le_max_left _ _).trans (le_max_right _ _)).trans_lt (lt_add_one _)
  have large:R₀<Real.exp a₀:=by
    calc
      R₀≤v:=le_max_left _ _
      _=Real.exp (Real.log v):=(Real.exp_log vp).symm
      _<Real.exp a₀:=Real.exp_lt_exp.mpr av
  let a':Idx→ℝ:=fun j=>j.elim a₀ (fun i=>a (some i))
  have farOld:∀s>a' none,∀y:Ang none,
      let curve (t:ℝ):M:=(N.product (t,(B.log none).symm (s,y))).val
      H.g (curve 0) (velocity curve 0) (velocity curve 0)<0:=by
    intro s hs y
    have st:(s,y)∈(B.log none).target:=by rw [B.target];exact ⟨ab.trans hs,mem_univ _⟩
    have rd:(B.log none) ((B.log none).symm (s,y))=(s,y):=(B.log none).right_inv st
    exact (af a₀ large).1 ((B.log none).symm (s,y)) ((B.log none).map_target st)
      (by rw [rd];exact hs.le)
  have widths(i:I):∃ K:Y i→Set (Y i),∃w>0,(∀y,∃j,y∈K j) ∧ (∀j,K j⊆(B.angle (some i) j).source) ∧
      ∀j,C30RTod5OnOneRealInnerSwitchTheTimelikeDirectionOfItsActualChosenCap N Qe B.log B.angle i j (κ i) w (X i) (K j):=
    (tested i).2 B.log B.angle rfl rfl
  choose innerRoom w wp cover inside applyInner using widths
  let room:∀i:Idx,Ang i→Set (Ang i)
    | none=>fun j=>(B.angle none j).source
    | some i=>innerRoom i
  have rc:∀i y,∃j,y∈room i j:=by
    intro i y
    cases i with
    | none=>exact ⟨y,B.angleCover none y⟩
    | some i=>exact cover i y
  have rs:∀i j,room i j⊆(B.angle i j).source:=by
    intro i j;cases i with
    | none=>exact Subset.rfl
    | some i=>exact inside i j
  obtain ⟨F,amp,wind,floor,fix,fs,field,tests,small⟩:=
    c30rTod5_the_actual_rim_phase_and_its_own_original_old_and_switch_widths_supply_a_single_early_head_with_all_later_physical_cut_bounds
      N B κ a' w wp X phase G (fun s y=>⟨(out s y).2.2.1,(out s y).2.2.2⟩)
      (fun i s y=>⟨(ins i s y).2.2.1,(ins i s y).2.2.2⟩)
      farOld (fun i=>(tested i).1)
  -- The outer head must dominate the separately prescribed harmonic
  -- comparison radius as well as the local cap travel widths.
  let floor' (i:Idx):ℝ:=max (floor i) a₀
  obtain ⟨n₀,z,zD,hFloor,Kc,qK,qSrc,head,calm,window,soon⟩:=
    c30rTod5_one_real_harmonic_head_and_one_original_compact_path_window_work_on_all_later_fills_of_that_same_end_book
      N N Book B a L domains k eAF r AF (fun q h=>(rad q h).1) src
      (fun q=>congrArg Prod.fst (reader q)) apart floor' y₀
  let b (n:ℕ)(i:Idx):ℝ:=max (Book.start i) (max (B.base i) (a i))+(n:ℝ)+1
  let c (n:ℕ)(i:Idx):ℝ:=b n i+1+Real.log 8+1
  let h:=c n₀
  let q₀:=H.actualOrbitProjection ⟨H.selectedEnd.ι z.val,zD⟩
  have hf:∀i,floor i<h i:=fun i=>((le_max_left _ _).trans (le_max_right _ _)).trans_lt (hFloor i)
  have ha:a₀<h none:=((le_max_right _ _).trans (le_max_right _ _)).trans_lt (hFloor none)
  have hb:∀i,B.base i<h i:=fun i=>(le_max_left _ _).trans_lt (hFloor i)
  refine ⟨h,z,zD,hb,Kc,qK,calm,?_⟩
  filter_upwards [soon] with n ⟨later,O,Oo,baseMem,qO,OSub,before,tube⟩
  have nc:∀i,h i<c n i:=by
    intro i
    have h':0<Real.log (8:ℝ):=Real.log_pos (by norm_num)
    have b':b n i<c n i:=by dsimp only [c];linarith
    exact (later i).trans_lt b'
  let K:=c30rTod5SameOriginalCut B.log (c n)
  obtain ⟨φ,p,v,D,A,R,P,W,angle,ratio,band,openBand,calibrated,tag,sides,dom,rd,shape,seed,model,
    unchanged,body,solve⟩:=
    c30rTod5_every_actual_installed_late_cut_solves_its_old_maximal_section_with_the_same_phase_calibrated_radii_and_only_its_actual_two_physical_signs_with_full_path_book
      N Qe Book B a L G kind curv rfl old terminal installed apart F fix man ne cp fs room rc rs amp wind field h hb n
      z.val zD window calm qSrc head later O Oo OSub baseMem before tube qO
  have hOpen:∀i,R.hiOpen i=
      (c30rTod5PhysicalDepthGap (c30rTod5IsOriginalAFLabel i) (c n i) (b n i))⁻¹*
      (if c30rTod5IsOriginalAFLabel i then 5*c30rTod5OriginalRatioScale (c30rTod5IsOriginalAFLabel i) (c n i)/2
        else c30rTod5OriginalRatioScale (c30rTod5IsOriginalAFLabel i) (c n i)):=by
    intro i
    exact (openBand i).trans (by rw [(shape i).2.2.2.1,(shape i).2.2.1])
  have aSwitch:∀i j x u,x∈R.physicalRoom (.switch ⟨i,j⟩ u)→
      R.lo i≤D.radius x.val.2.val→D.radius x.val.2.val≤R.hi i→
      h i≤(B.log i x.val.2.val).1→(B.log i x.val.2.val).2∈room i j→
      let C:=A.closedWrittenDoubleCover.repackNative L
      let y:=C.chart (.inr ⟨i,j⟩) x
      let v:=actualAxisRepack.symm ((1:ℝ),L (0,-P.producesIntrinsicCaps.drift ⟨i,j⟩ (1,y)))
      actualFillingPair4 ((W.actualWholePhysicalFill old terminal).actualTensor 1 (.inr ⟨i,j⟩) y) v v<0:=by
    intro i j x u sw lo hi dep own
    cases i with
    | none =>
      let g:=P.gapUnits none
      have γ:∀(j:Ang none) β,
          let dθ:Ω→L[ℝ]V₂:=mfderiv I₂ Iₙ ((B.angle none j).symm:Ω→Ang none) β
          P.γ ⟨none,j⟩ (1,β)=
            (c30rTod5ActualOuterIntrinsicRoundGram (lift:Ang none→ActualEndUnitSphere) ((B.angle none j).symm β)).bilinearComp dθ dθ:=by
        intro j β J
        rw [(seed ⟨none,j⟩ (1,β)).2.1]
        change (G.γ none 1 ((B.angle none j).symm β)).bilinearComp J J=_
        rw [(out 1 ((B.angle none j).symm β)).2.1]
      have still:∀(j:Ang none) β,P.Y ⟨none,j⟩ (1,β)=0 ∧ P.W ⟨none,j⟩ (1,β)=0:=by
        intro j β
        have a₀':=(out 1 ((B.angle none j).symm β)).2.2
        rw [(seed ⟨none,j⟩ (1,β)).2.2.1,(seed ⟨none,j⟩ (1,β)).2.2.2]
        change (mfderiv Iₙ I₂ (B.angle none j) ((B.angle none j).symm β) (G.Yfield none 1 ((B.angle none j).symm β)):Ω)=0 ∧
          (mfderiv Iₙ I₂ (B.angle none j) ((B.angle none j).symm β) (G.Wfield none 1 ((B.angle none j).symm β)):Ω)=0
        rw [a₀'.1,a₀'.2]
        exact ⟨map_zero _,map_zero _⟩
      exact (af a₀ large).2 (c n) p φ D L A R W P dom rd model g (P.gapUnitsPos none)
        (by simpa only [c30rTod5IsOriginalAFLabel,if_true] using calibrated none)
        (by simpa only [(shape none).2.2.1,c30rTod5IsOriginalAFLabel,if_true] using (band none).1)
        (by simpa only [(shape none).2.2.1,c30rTod5IsOriginalAFLabel,if_true] using (band none).2)
        tag (shape none).1 (shape none).2.2.2.2 rfl
        (by simpa only [c30rTod5IsOriginalAFLabel] using (shape none).2.2.1)
        γ still old terminal u j x sw lo hi (ha.le.trans dep)
    | some i =>
      letI:ChartedSpace Ω (Ang (some i)):=B.ch (some i)
      let j₀:Aw:=⟨some i,j⟩
      let eθ:OpenPartialHomeomorph (Y i) Ω:=B.angle (some i) j
      let g:=P.gapUnits (some i)
      have eps:P.scale (some i)=c30rTod5OriginalRatioScale false (c n (some i)):=(shape (some i)).2.2.1
      have angular:∀y∈eθ.source,
          let z:=eθ y
          let v:=mfderiv I₂ I₂ (eθ:Y i→Ω) y
          P.Γ j₀ (1,z)=(X i).Γ y ∧
          P.γ j₀ (1,z)=c30rTod5LiteralAngularGramWrittenIn (X i).γ eθ z ∧
          P.Y j₀ (1,z)=v ((X i).Y y) ∧ P.W j₀ (1,z)=v ((X i).W y):=by
        intro y ys z v
        have inv:eθ.symm z=y:=eθ.left_inv ys
        obtain ⟨g0,γ0,Y0,W0⟩:=seed j₀ (1,z)
        change P.Γ j₀ (1,z)=G.Γ (some i) 1 (eθ.symm z) at g0
        change P.γ j₀ (1,z)=c30rTod5LiteralAngularGramWrittenIn (G.γ (some i) 1) eθ z at γ0
        change P.Y j₀ (1,z)=mfderiv I₂ I₂ (eθ:Y i→Ω) (eθ.symm z) (G.Yfield (some i) 1 (eθ.symm z)) at Y0
        change P.W j₀ (1,z)=mfderiv I₂ I₂ (eθ:Y i→Ω) (eθ.symm z) (G.Wfield (some i) 1 (eθ.symm z)) at W0
        rw [inv] at g0 Y0 W0
        have gg:G.γ (some i) 1=(X i).γ:=funext (fun z=>(ins i 1 z).2.1)
        rw [gg] at γ0
        exact ⟨g0.trans (ins i 1 y).1,γ0,Y0.trans (congrArg v (ins i 1 y).2.2.1),
          W0.trans (congrArg v (ins i 1 y).2.2.2)⟩
      exact applyInner i j (c n) p φ D L A R W P dom rd model g (P.gapUnitsPos _) (small h (c n) hf nc i)
        (by simpa only [c30rTod5IsOriginalAFLabel,Bool.false_eq_true,if_false] using calibrated (some i))
        (by simpa only [eps,c30rTod5IsOriginalAFLabel,Bool.false_eq_true,if_false] using (band (some i)).1)
        (by simpa only [eps,c30rTod5IsOriginalAFLabel,Bool.false_eq_true,if_false] using (band (some i)).2)
        (congrFun tag j₀) (shape (some i)).1 (shape (some i)).2.1 (shape (some i)).2.2.2.2 rfl eps
        angular old terminal u x own sw lo hi
  have hiOne(i:Idx):R.hi i<1:=by
    let a':=b n i+1/2
    have b':b n i<a':=by dsimp only [a'];linarith
    have c':a'+Real.log 8<c n i:=by dsimp only [a',c];linarith
    have tiny:=c30rTod5_the_true_log_depths_force_the_actual_fixed_ratio_model_band_scales_and_the_same_old_reference_rim
      (c30rTod5IsOriginalAFLabel i) (b n i) a' (c n i) b' c'
    exact ((R.hiLtOpen i).trans_le (hOpen i).le).trans
      (tiny.2.2.2.2.2.2.2.2.1.trans tiny.2.2.2.2.2.2.2.2.2.1)
  have stays(q:K)(small:∀i,q.val∈(B.log i).source→(B.log i q.val).1<b n i):
      q∉R.baseClosed:=by
    have price(i:Idx)(hq:q.val∈(B.log i).source):D.radius q.val=1:=by
      have ph:1≤φ i ((B.log i q.val).1):=(angle i).2.2.2.1.ge.trans
        ((angle i).2.1.antitone (small i hq).le)
      rw [D.exactClippedRadius i q.val hq,min_eq_left (ph.trans (le_max_right _ _))]
    intro hq
    obtain ⟨i,hi,bad⟩:=mem_iUnion.mp hq
    have sr:q.val∈(B.log i).source:=by rw [sides i] at hi;exact hi
    change D.radius q.val≤R.hi i at bad
    rw [price i sr] at bad
    exact (hiOne i).not_ge bad
  obtain ⟨j,J,F',height,solved,charts,reads,g,adm,aMetric,aTime,aCross,aLor,aFamily,pathBook⟩:=solve (tests h hf) aSwitch
  exact ⟨φ,p,D,A,R,P,W,OSub qO,angle,band,calibrated,tag,sides,dom,rd,shape,seed,funext model,hOpen,stays,body,
    j,J,F',height,solved,charts,reads,g 1 (by simp),adm,aMetric,aTime,aCross,aLor,aFamily,pathBook⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_native_old_maximal_solver_keeps_the_actual_physical_radius_and_every_cap_and_switch_field_on_each_unchanged_late_counted_double
