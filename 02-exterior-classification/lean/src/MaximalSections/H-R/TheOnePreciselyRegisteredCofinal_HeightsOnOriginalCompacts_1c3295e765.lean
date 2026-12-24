import C30RTod5TheActualOldMaximalSolutionKeepsTheSamePhysicalEndRadiusCapAndSwitchOnEveryLateOriginalDoubleR3
import C30RTod5EverySolvedOldMemberOfTheActualPhysicalExhaustionKeepsItsLiteralHeightForTheOriginalCompactBounds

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
def C30RTod5TheActualSolvedPhysicalHeightWithItsOriginalNativePowerBarrierRooms
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (B:letI:=H.actualOrbitChartedSpace;C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(b c:Idx→ℝ)
    (κ:I→ℝ)(G:letI : ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace;letI:=B.ch;C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang)
    (old:Bool×Q)(terminal:Aw)(q₀:Q)(h:Q→ℝ):Prop :=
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
          C30RTod5WholeActualTwoWayFilledPathBook A' D' (actualFillingDoubleIncl d true ⟨q₀,inK⟩) ∧
          h=c30rTod5PositiveFillingHeightOnOriginalBase K d u

theorem c30rTod5_the_same_exact_cap_and_switch_maximal_heights_are_uniformly_bounded_on_every_fixed_original_compact_and_keep_their_literal_graphs
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (Book:ActualGraphNativeLogClockCollars Q Idx)
    (B:letI:=H.actualOrbitChartedSpace;C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (a:Idx→ℝ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)(κ:I→ℝ)
    (G:letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace;letI:=B.ch;
      C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang)
    (domains:C30RTod5AllActualCofinalFillingDomainsAndTheirLiteralSignedSwitchScales Book B a L)
    (old:Bool×Q)(terminal:Aw)
    (z:H.FarLabel)(zD:H.selectedEnd.ι z.val∈H.outside)
    (calm:let q:=H.actualOrbitProjection ⟨H.selectedEnd.ι z.val,zD⟩;let x:=(N.product (0,q)).val
      H.g x (H.T x) (H.T x)<0):
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:Fintype Idx:=Fintype.ofFinite Idx
    let q₀:=H.actualOrbitProjection ⟨H.selectedEnd.ι z.val,zD⟩
    let b(n:ℕ)(i:Idx):ℝ:=max (Book.start i) (max (B.base i) (a i))+(n:ℝ)+1
    let c(n:ℕ)(i:Idx):ℝ:=b n i+1+Real.log 8+1
    let K(n:ℕ):Set Q:=c30rTod5SameOriginalCut B.log (c n)
    (∀ᶠ n in atTop,C30RTod5TheActualOldSolvedPhysicalCutRetainsEachPowerBarrierOnItsOwnExactCapAndSwitchScale
      N Qe B L (b n) (c n) κ G old terminal q₀)→
    ∃ (m:ℕ)(f:ℕ→Q→ℝ),
      (∀n, C30RTod5TheActualSolvedPhysicalHeightWithItsOriginalNativePowerBarrierRooms
        N Qe B L (b (n+m)) (c (n+m)) κ G old terminal q₀ (f n)) ∧
      (∀n,f n q₀=0) ∧
      ∀ T:Set Q,IsCompact T→∃ A:ℝ,∀ᶠ n in atTop,∀q∈T,|f n q|≤A := by
  classical
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:Fintype Idx:=Fintype.ofFinite Idx
  intro q₀ b c K oldSolved
  obtain ⟨m,late⟩:=eventually_atTop.mp oldSolved
  have selected(n:ℕ):∃f:Q→ℝ,
      C30RTod5TheActualSolvedPhysicalHeightWithItsOriginalNativePowerBarrierRooms
        N Qe B L (b (n+m)) (c (n+m)) κ G old terminal q₀ f:=by
    have sat:=late (n+m) (Nat.le_add_left m n)
    unfold C30RTod5TheActualOldSolvedPhysicalCutRetainsEachPowerBarrierOnItsOwnExactCapAndSwitchScale at sat
    obtain ⟨φ,p,X,A,R,P,W,base,shape,bands,calibrated,tag,side,dom,read,rates,seed,model,hi,stays,raw,j,J,F,u,sol,chart,reads,field,D,matchD,time,cross,lor,all,paths⟩:=sat
    exact ⟨c30rTod5PositiveFillingHeightOnOriginalBase (K (n+m)) (X.radius∘Subtype.val) u,
      φ,p,X,A,R,P,W,base,shape,bands,calibrated,tag,side,dom,read,rates,seed,model,hi,stays,raw,j,J,F,u,sol,chart,reads,field,D,matchD,time,cross,lor,all,paths,rfl⟩
  choose f reads using selected
  refine ⟨m,f,reads,?_,?_⟩
  · intro n
    obtain ⟨φ,p,X,A,R,P,W,base,shape,bands,calibrated,tag,side,dom,read,rates,seed,model,hi,stays,raw,j,J,F,u,sol,chart,native,field,D,matchD,time,cross,lor,all,paths,hf⟩:=reads n
    rw [hf]
    unfold c30rTod5PositiveFillingHeightOnOriginalBase
    rw [dite_eq_left base]
    exact sol.2.1
  · intro T TC
    obtain ⟨window,soon⟩:=
      c30rTod5_every_original_compact_gets_its_causal_window_with_the_same_normalization_orbit_and_the_literal_retainment_in_all_later_fills
        N z zD Book B a L domains T TC
    obtain ⟨g,gL⟩:=eventually_atTop.mp soon
    let xa:H.actualOutsideOpen:=⟨H.flow.eval window.a (H.selectedEnd.ι z.val),H.outside_stationary window.a zD⟩
    let xb:H.actualOutsideOpen:=⟨H.flow.eval window.b (H.selectedEnd.ι z.val),H.outside_stationary window.b zD⟩
    refine ⟨|(N.product.symm xa).1|+|(N.product.symm xb).1|,?_⟩
    filter_upwards [eventually_ge_atTop g] with n Nn
    obtain ⟨O,OK,Oo,TO,zO,tube,retained⟩:=gL (n+m) (Nn.trans (Nat.le_add_right n m))
    obtain ⟨φ,p,X,A,R,P,W,base,shape,bands,calibrated,tag,side,dom,read,rates,seed,model,hi,stays,raw,j,J,F,u,sol,chart,native,field,D,matchD,time,cross,lor,all,paths,hf⟩:=reads n
    have small:=c30rTod5_the_actual_old_graph_on_an_original_physical_cut_has_the_unchanged_original_compact_path_time_bound
      N Qe B.log (c (n+m)) φ X L A R W old terminal T z.val window O Oo OK TO
      (retained φ X A R (fun i=>⟨(shape i).2.1,(shape i).2.2.2.1⟩) side hi) tube zD zO calm
      _ D F j chart u sol matchD field time cross lor
    rwa [hf]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_exact_cap_and_switch_maximal_heights_are_uniformly_bounded_on_every_fixed_original_compact_and_keep_their_literal_graphs
