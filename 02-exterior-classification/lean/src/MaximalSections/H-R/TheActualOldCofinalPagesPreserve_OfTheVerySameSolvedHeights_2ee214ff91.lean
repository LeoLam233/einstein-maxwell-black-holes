import C30RTod5TheExactRetainedOldPhysicalPageCarriesItsOwnExistingSolverAndItsUnchangedWholeRimMetricR4
import C30RTod5TheSameOriginalLevelOneSolverUsesItsActualTemporalNormalAndTheSameStationaryOuterAnchorWithoutPrepayingMassR4
import C30RTod5TheOnePreciselyRegisteredCofinalMaximalHeightSequenceKeepsAllItsTrueCapAndSwitchFieldsWithUniformHeightsOnOriginalCompacts

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H
local notation "Ω" => (ℝ×ℝ)

/-- The retained book of one already solved original graph. The
positive page, normalized old solve, future column, and affine
reference all belong to the same actual late cut. -/
structure C30RTod5TheSameOldRetainedPageWithItsLiteralOriginalCutAndDouble
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (q₀:Q)(f:Q→ℝ)(O:Set Q) where
  K : Set Q
  d : K→ℝ
  inside : O⊆K
  zeroInside : q₀∈K
  t2 : T2Space (ActualFillingDouble d)
  compact : CompactSpace (ActualFillingDouble d)
  conn : PreconnectedSpace (ActualFillingDouble d)
  ne : Nonempty (ActualFillingDouble d)
  atlas : ChartedSpace SpaceModel (ActualFillingDouble d)
  man : letI:=atlas;IsManifold CutModel ∞ (ActualFillingDouble d)
  A : ActualSpatialMetricAtlas (ActualFillingDouble d)
  F : C30RTod5ActualSameFillingSharpFamily A
  P : OpenPartialHomeomorph Q (ActualFillingDouble d)
  future : C30RTod5PhysicalFutureAffineColumn A F 1
  u : BoundedContinuousFunction (ActualFillingDouble d) ℝ
  zero : letI:=atlas;C30RTod5ActualNormalizedSharpZero F (actualFillingDoubleIncl d true ⟨q₀,zeroInside⟩) 1 u
  source : P.source=O
  read : ∀q (hq:q∈O),P q=actualFillingDoubleIncl d true ⟨q,inside hq⟩
  inverse : letI:=H.actualOrbitChartedSpace;letI:=atlas;
    ContMDiffOn CutModel CutModel ∞ P.symm P.target
  inverseAtlas : letI:=atlas;∀x,
    ContMDiffOn CutModel CutModel ∞ (A.chart x).symm (A.chart x).target
  sameHeight : ∀q∈O,f q=u (P q)
  literalHeight : f=c30rTod5PositiveFillingHeightOnOriginalBase K d u
  lorentz : ∀ x y,y∈(A.chart x).target→∃ E:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
    ∀ a b,actualFillingPair4 (F.G 1 x y) a b=graphMinkowskiPair (E a) (E b)
  initial :
    let base:=actualFillingDoubleIncl d true ⟨q₀,zeroInside⟩
    let y:=A.chart base base
    let G:=(F.nativeSharp 1).metricAt 0 base
    let z:=actualFillingNativeADMRead base y
    let W:=actualAxisRepack.symm ((1:ℝ),future.v base y)
    chartB G z (eAxis 0) (eAxis 0)<0 ∧ chartB G z W (eAxis 0)<0
  register : letI:=H.actualOrbitChartedSpace;
    ∀p q,p∈O→q∈O→q∈(extChartAt CutModel p).source→
      let a:=extChartAt CutModel p
      P q∈(A.chart (P p)).source ∧ A.chart (P p) (P q)=a q ∧
      ∀t:ℝ,(F.nativeSharp 1).metricAt 0 (P p) (actualAxisRepack.symm (t,a q))=
        c30rGSharpFromOriginal N Qe p 1 (actualAxisRepack.symm (t,a q))

variable {I:Type*}[Finite I] {Y:I→Type*}[∀i,TopologicalSpace (Y i)]
local notation "Idx" => Option I
local notation "Ang" => C30RTod5SharpRimAngle Y
local notation "Nov" => C30RTod5SharpRimVectorModel (I:=I)
local notation "Aw" => (Σ j:Idx,Ang j)

set_option maxHeartbeats 0 in
/-- There is one retained positive page per late physical solution,
not one page per compact used to test its limit. Its genuine
open source contains every fixed original compact eventually. -/
theorem c30rTod5_all_late_actual_old_solutions_keep_the_one_open_positive_page_its_true_future_anchor_and_its_own_literal_cut_and_height
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (Book:ActualGraphNativeLogClockCollars Q Idx)
    (B:letI:=H.actualOrbitChartedSpace;C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (a:Idx→ℝ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)(κ:I→ℝ)(old:Bool×Q)(terminal:Aw)(q₀:Q)
    (calm:let x:=(N.product (0,q₀)).val;H.g x (H.T x) (H.T x)<0)
    (m:ℕ)(f:ℕ→Q→ℝ)
    (domains:C30RTod5AllActualCofinalFillingDomainsAndTheirLiteralSignedSwitchScales Book B a L):
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:Fintype Idx:=Fintype.ofFinite Idx
    letI:∀j:Idx,ChartedSpace (Nov j) (Ang j):=B.ch
    let b(n:ℕ)(j:Idx):ℝ:=max (Book.start j) (max (B.base j) (a j))+(n:ℝ)+1
    let c(n:ℕ)(j:Idx):ℝ:=b n j+1+Real.log 8+1
    ∀(G:C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang),
    (∀n,C30RTod5TheActualSolvedPhysicalHeightWithItsOriginalNativePowerBarrierRooms
      N Qe B L (b (n+m)) (c (n+m)) κ G old terminal q₀ (f n))→
    ∃O:ℕ→Set Q,(∀n,IsOpen (O n)) ∧
      (∀T:Set Q,IsCompact T→∀ᶠ n in atTop,T⊆O n) ∧
      ∀ᶠ n in atTop,Nonempty (C30RTod5TheSameOldRetainedPageWithItsLiteralOriginalCutAndDouble N Qe q₀ (f n) (O n)):=by
  classical
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  letI:T2Space Q:=H.actualOutsideOrbitT2
  letI:Fintype Idx:=Fintype.ofFinite Idx
  letI:∀j:Idx,ChartedSpace (Nov j) (Ang j):=B.ch
  intro b c G solved
  let K (n:ℕ):Set Q:=c30rTod5SameOriginalCut B.log (c (n+m))
  let S(n:ℕ):Set Q:={q:Q|∀i,q∈(B.log i).source→(B.log i q).1<b (n+m) i}
  let O(n:ℕ):Set Q:=interior (S n)
  have cn(n:ℕ)(i:Idx):b (n+m) i<c (n+m) i:=by
    have h:=Real.log_nonneg (by norm_num : (1:ℝ)≤8)
    dsimp only [c]
    linarith only [h]
  have keep(n:ℕ):O n⊆K n:=by
    intro q h bad
    obtain ⟨i,hi,deep⟩:=mem_iUnion.mp bad
    exact (deep.trans (((interior_subset h) i hi).trans (cn n i))).false
  have opens(n:ℕ):IsOpen (O n):=isOpen_interior
  have together(T:Set Q)(TC:IsCompact T):∀ᶠ n in atTop,T⊆O n:=by
    have p:=domains.2 T TC
    have later:∀ᶠ n:ℕ in atTop,
        ∃V:Set Q,IsOpen V ∧ T⊆V ∧ V⊆K n ∧
          ∀q∈V,∀i,q∈(B.log i).source→(B.log i q).1<b (n+m) i:=
      (tendsto_add_atTop_nat m).eventually p
    filter_upwards [later] with n ⟨V,Vo,TV,_,Vs⟩
    exact TV.trans (interior_maximal (fun q h=>Vs q h) Vo)
  refine ⟨O,opens,together,?_⟩
  filter_upwards [together ({q₀}:Set Q) isCompact_singleton] with n coverBase
  obtain ⟨φ,p,X,A,R,Pcap,W,inK,shape,thresholds,pwrite,tag,side,dom,rd,rates,seed,model,hi,stays,raw,
    j,ij,F,u,zero,chart,native,metric,D',sameD,time,cross,lor,allSolved,paths,hf⟩:=solved n
  let d:=X.radius∘(Subtype.val:K n→Q)
  let D:=ActualFillingDouble d
  let Cov:=A.closedWrittenDoubleCover.repackNative L
  letI:ChartedSpace SpaceModel D:=Cov.sameChartedSpace d
  letI:IsManifold CutModel ∞ D:=Cov.sameDoubleIsManifold d
  letI:CompactSpace (K n):=isCompact_iff_compactSpace.mp X.compactCut
  letI:ConnectedSpace (K n):=isConnected_iff_connectedSpace.mp X.connectedCut
  letI:CompactSpace D:=actualFillingDouble_compact d A.dcont
  letI:ConnectedSpace D:=actualFillingDouble_connected d A.dcont X.nonemptyRim
  let Z:=W.actualWholePhysicalFill old terminal
  let A':=((Z.originalReferenceBookWithin W.one).asPrescribedStationaryCoordinateBook j ij).ownSpatialAtlas
  let qK:K n:=⟨q₀,inK⟩
  let x₀:=actualFillingDoubleIncl d true qK
  letI:Nonempty D:=⟨x₀⟩
  have retained(q:Q)(h:q∈O n):(⟨q,keep n h⟩:K n)∉R.baseClosed:=
    stays ⟨q,keep n h⟩ (interior_subset h)
  have qO:q₀∈O n:=coverBase (mem_singleton _)
  have qPos:0<X.radius q₀:=by
    refine lt_of_le_of_ne (X.rangeRadius q₀).1 (Ne.symm ?_)
    intro E
    obtain ⟨i,qi,deep⟩:=(X.zeroSection q₀ inK).mp E
    have ht:(B.log i q₀).1<b (n+m) i:=(interior_subset qO) i qi
    exact (ne_of_lt (ht.trans (cn n i))) deep
  have ax:j x₀=.inl (true,q₀):=native qK true qPos
  have norm (q:Q)(hq:q∈O n):|c30rTod5PositiveFillingHeightOnOriginalBase (K n) d u q|≤‖u‖:=by
    unfold c30rTod5PositiveFillingHeightOnOriginalBase
    rw [dite_eq_left (keep n hq)]
    simpa only [Real.norm_eq_abs] using u.norm_coe_le_norm (actualFillingDoubleIncl d true ⟨q,keep n hq⟩)
  obtain ⟨P,src,read,Ps,_,reg⟩:=
    c30rTod5_the_original_unchanged_open_rim_buffer_supplies_the_exact_retained_page_and_all_the_native_solver_rim_inputs
      N Qe B.log (c (n+m)) φ X L A R W side old terminal qK (O n) (O n) (opens n) Subset.rfl (keep n)
      retained raw A' F j u ‖u‖ chart (fun p h=>native p true h) metric norm
  have smooth(x:D):ContMDiffOn CutModel CutModel ∞ (A'.chart x).symm (A'.chart x).target:=by
    rw [chart x]
    exact contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I:=CutModel) (n:=∞) ⟨j x,rfl⟩)
  have Lor(x:D)(y:SpaceModel)(hy:y∈(A'.chart x).target):∃ E:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀a b,actualFillingPair4 (F.G 1 x y) a b=graphMinkowskiPair (E a) (E b):=by
    rw [←sameD x y]
    exact lor 1 x y hy
  have trueTime(x:D)(y:SpaceModel)(hy:y∈(A'.chart x).target):((F.G 1 x y)⁻¹) 0 0<0:=by
    rw [←sameD x y]
    exact time 1 x y hy
  have initG:F.G 1 x₀ (A'.chart x₀ x₀)=
      c30rGSharpFromOriginal N Qe q₀ 1 (actualAxisRepack.symm (0,(extChartAt CutModel q₀) q₀)):=by
    rw [metric,chart x₀,ax]
    exact (raw qK (retained q₀ qO) true q₀ (mem_extChartAt_source q₀)).2.2 0
  obtain ⟨C,init⟩:=c30rTod5_the_same_original_marked_causal_anchor_and_temporal_rows_pay_the_actual_future_observer_of_the_already_chosen_old_solver
    N Qe A' F x₀ q₀ calm trueTime initG
  have hread(q:Q)(hq:q∈O n):f n q=u (P q):=by
    rw [hf,read q hq]
    unfold c30rTod5PositiveFillingHeightOnOriginalBase
    rw [dite_eq_left (keep n hq)]
  exact ⟨⟨K n,d,keep n,inK,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,A',F,P,C,u,zero,src,read,Ps,smooth,hread,hf,Lor,init,reg⟩⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_all_late_actual_old_solutions_keep_the_one_open_positive_page_its_true_future_anchor_and_its_own_literal_cut_and_height
