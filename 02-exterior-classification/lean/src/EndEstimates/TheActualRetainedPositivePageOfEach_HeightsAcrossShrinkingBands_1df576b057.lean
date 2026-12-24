import C30RTod5TheSameChosenClosedSharpCausalBookRetainsItsOwnMovingComparisonFutureColumnAtEveryActualPoint
import C30RTod5TheSameRecenteredExtremeRootPaysItsWholeDeepPowerHeightFromOneFixedPhysicalReferenceRimAcrossDifferentFillingBandsR4
import C30RTod5TheSameCofinalComparisonCutMeetsAllTrueOuterAndInnerPhysicalRadiusPricesAndKeepsItsWholeMarkedSphereR2

namespace EMClassification.Tod4
section OriginalClockPath
open Set Filter Function MeasureTheory TopologicalSpace Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open Tod3.SpinClifford Tod3.SpinWeak Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

variable {M S T E I:Type*}
  [TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [NormedAddCommGroup E][NormedSpace ℝ E][Fintype I]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
  {D:RestActualOriginalPhysicalEndReceipt H τ}{Qe:ActualNormalizedErnstPotentials H}
  {K:Set (C30RBase H)}{d:C30RBase H→ℝ}
  {A:ActualFillingOriginalInteriorAndTerminalCharts (fun q:K=>d q.val) (C30RBase H) T E}
  {L:(ℝ×E)≃L[ℝ]SpaceModel}{R:C30RTod5ActualSameTruncationShellRoster A L I}
local notation "X" => (ActualFillingDouble (fun q:K=>d q.val))

/-- Fix the physical compact and the two original observation events first. Whenever the chosen late double retains their open causal carrier, its own already selected F and future column transport both original paths on both copies. No relation is imposed between that compact and the annular threshold for the current lower parameter cutoff. -/
private theorem fixedTruePathsInTheSelectedFilling6
    (δ:ℝ)(δ0:0≤δ)
    (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster D Qe A L R (Icc δ 1))
    (old:Bool×C30RBase H)(terminal:T)
    (xc:CompactSpace X)(xn:ConnectedSpace X)(xt:T2Space X)(xs:SecondCountableTopology X)
    (dC:Continuous d)
    (gap:∀x∈H.outside,c30rOriginalF H x<1)
    (U₀:Set (C30RBase H))(z:SpaceModel)
    (core:C30RTod5FixedOriginalCausalWindow H z (c30rTod5FixedOriginalZeroCore D U₀))
    (O:Set (C30RBase H))(Oo:IsOpen O)(OK:O⊆K)(UO:U₀⊆O)
    (keep:∀q (Q:q∈O),(⟨q,OK Q⟩:K)∉R.baseClosed)
    (tube:∀x (p:x∈core.tube),H.actualOrbitProjection ⟨x,core.exterior p⟩∈O)
    (zD:H.selectedEnd.ι z∈H.outside)
    (zO:H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩∈O)
    (calm:let q:=H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩
       let x:=(D.product (0,q)).val
       H.g x (H.T x) (H.T x)<0):
    let C:=A.closedWrittenDoubleCover.repackNative L
    let _ : ChartedSpace SpaceModel X:=C.sameChartedSpace (fun q:K=>d q.val)
    let Z:=W.actualWholePhysicalFill old terminal
    let q₀:=H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩
    let q (b:Bool):=actualFillingDoubleIncl (fun q:K=>d q.val) b ⟨q₀,OK zO⟩
    let xl:H.actualOutsideOpen:=⟨H.flow.eval core.a (H.selectedEnd.ι z),H.outside_stationary core.a zD⟩
    let xr:H.actualOutsideOpen:=⟨H.flow.eval core.b (H.selectedEnd.ι z),H.outside_stationary core.b zD⟩
    let T₀:=|(D.product.symm xl).1|+|(D.product.symm xr).1|
    ∀(j:X→C30RTod5SignedFillIndex H T)(J:∀x,x∈(C.chart (j x)).source)
      (A':ActualSpatialMetricAtlas X)(F:C30RTod5ActualSameFillingSharpFamily A')
      (U:∀s:Icc δ (1:ℝ),C30RTod5PhysicalFutureAffineColumn A' F s.val),
      (∀p,A'.chart p=C.chart (j p))→
      (∀s∈Icc δ (1:ℝ),∀p y,F.G s p y=Z.actualTensor s (j p) y)→
      (∀p i j,ContDiffOn ℝ ∞ (fun z:ℝ×SpaceModel=>F.G z.1 p z.2 i j) (Icc δ 1×ˢ(A'.chart p).target))→
      (∀s∈Icc δ 1,∀p y,y∈(A'.chart p).target→∃J:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀u v,actualFillingPair4 (F.G s p y) u v=graphMinkowskiPair (J u) (J v))→
      (∀s:Icc δ (1:ℝ),∀p y,(U s).v p y=
         (1-R.observerJoinCoefficient ((A'.chart p).symm y)) • c30rTod5ActualUnitTimeSpatialColumn (F.G 1 p y)+
         R.observerJoinCoefficient ((A'.chart p).symm y) • c30rTod5ActualUnitTimeSpatialColumn (F.G s.val p y))→
      (∀p y,y∈(A'.chart p).target→Continuous (fun s:Icc δ (1:ℝ)=>(U s).v p y))→
      (∀ b:Bool,∀s:Icc δ (1:ℝ),let p:=q b;let y:=A'.chart p p
         let G:=(F.nativeSharp s.val).metricAt 0 p;let z:=actualFillingNativeADMRead p y
         let v:=actualAxisRepack.symm ((1:ℝ),(0:SpaceModel));let w:=actualAxisRepack.symm ((1:ℝ),(U s).v p y)
         chartB G z v v<0 ∧ chartB G z v w<0) ∧
      ∀b:Bool,∀s:Icc δ (1:ℝ),∀p:K,p.val∈U₀→
         let x:=actualFillingDoubleIncl (fun q:K=>d q.val) b p
         C30RTod5TrueSharpFilledTimelikeChain A' F s.val (U s) (-T₀,q b) (0,x) ∧
         C30RTod5TrueSharpFilledTimelikeChain A' F s.val (U s) (0,x) (T₀,q b):=by
  classical
  intro C cs Z q₀ q xl xr T₀
  letI:ChartedSpace SpaceModel X:=cs
  letI:IsManifold CutModel ∞ X:=C.sameDoubleIsManifold (fun q:K=>d q.val)
  letI:CompactSpace X:=xc
  letI:ConnectedSpace X:=xn
  letI:T2Space X:=xt
  letI:SecondCountableTopology X:=xs
  letI:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
  letI:T2Space (C30RBase H):=H.actualOutsideOrbitT2
  intro j J A' F U cj same joint lor Uread Ucontinuous
  have small:∀q:K,c30rOriginalF H (D.product (0,q.val)).val<1:=fun q=>gap _ (D.product (0,q.val)).property
  let M (s:ℝ)(p:X)(y:SpaceModel):SpaceModel:=
    (1-R.observerJoinCoefficient ((A'.chart p).symm y)) • c30rTod5ActualUnitTimeSpatialColumn (F.G 1 p y)+
      R.observerJoinCoefficient ((A'.chart p).symm y) • c30rTod5ActualUnitTimeSpatialColumn (F.G s p y)
  have atOne(p:X)(y:SpaceModel):M 1 p y=c30rTod5ActualUnitTimeSpatialColumn (F.G 1 p y):=by
    dsimp only [M]
    rw [←add_smul,sub_add_cancel,one_smul]
  have time (p:X)(y:SpaceModel)(Y:y∈(A'.chart p).target):((F.G 1 p y)⁻¹) 0 0<0:=by
    rw [same 1 W.one p y]
    exact (Z.originalReferenceBookWithin W.one).temporal (j p) y (cj p ▸ Y)
  have chart (p:X):A'.chart p∈IsManifold.maximalAtlas CutModel ∞ X:=by
    rw [cj p]
    exact IsManifold.subset_maximalAtlas (I:=CutModel) (n:=∞) ⟨j p,rfl⟩
  have he (p:X):ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A'.chart p).symm (A'.chart p).target:=
    contMDiffOn_symm_of_mem_maximalAtlas (chart p)
  have hq (p:X):ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A'.chart p) (A'.chart p).source:=
    contMDiffOn_of_mem_maximalAtlas (chart p)
  obtain ⟨D',_,D1,dt,cross,frames⟩:=
    c30rTod5_the_stationary_sharp_filling_at_one_produces_its_own_original_ADM_atlas_and_exact_old_homotopy
      A' F time (lor 1 W.one)
  have oneZ (x:X)(y:SpaceModel)(_ :y∈(A'.chart x).target):
      D'.metricAt 1 x (actualFillingNativeADMRead x y)=Z.actualTensor 1 (j x) y:=
    (D1 x y).trans (same 1 W.one x y)
  have cc(p:X)(y:SpaceModel)(Y:y∈(A'.chart p).target):ContinuousOn (fun s:ℝ=>M s p y) (Icc δ (1:ℝ)):=by
    apply continuousOn_iff_continuous_restrict.mpr
    have eq:(fun s:Icc δ (1:ℝ)=>(U s).v p y)=(fun s:Icc δ (1:ℝ)=>M s.val p y):=funext (fun s=>Uread s p y)
    change Continuous (fun s:Icc δ (1:ℝ)=>M s.val p y)
    rw [←eq]
    exact Ucontinuous p y Y
  let K₀:=c30rTod5FixedOriginalZeroCore D U₀
  have kzero:∀x∈K₀,W.time x.val=0:=by
    rintro _ ⟨q,_,rfl⟩
    exact W.timeRead 0 q
  have make(b:Bool):=W.actualOldCarrierProducesEachRetainedPhysicalCopy dC old terminal O Oo OK keep z zD zO calm
    core.a core.b K₀ core.tube core.exterior tube kzero b A' D' j cj he hq (frames 0) (dt 0) cross oneZ
  choose P Ps pin pack using make
  choose oldCore ctime corbit using pack
  have ref(b:Bool):P b q₀=q b:=pin b q₀ zO
  have rank(b:Bool)(x:X)(xp:x∈insert (P b q₀) ((oldCore b).q '' core.tube)):
      let y:=A'.chart x x
      sharpNorm (F.G 1 x y) stationTime<1∧∀s∈Icc δ (1:ℝ),∃(a ℓ:ℝ),
        0<a∧ℓ∈Icc (0:ℝ) 1∧F.G s x y=horizontalSharpMetric (F.G 1 x y) stationTime ℓ a:=by
    have own:∃ p∈O,P b p=x:=by
      rcases mem_insert_iff.mp xp with e|e
      · exact ⟨q₀,zO,e.symm⟩
      · obtain ⟨m,mm,mx⟩:=e
        let p:=H.actualOrbitProjection ⟨m,core.exterior mm⟩
        have read: (oldCore b).q m=P b p:=by
          rw [corbit b]
          exact c30rTod5OriginalRetainedProductPoint_on_original_exterior H (P b) (P b q₀) ⟨m,core.exterior mm⟩
        exact ⟨p,tube m mm,read.symm.trans mx⟩
    obtain ⟨p,pO,eq⟩:=own
    let u:K:=⟨p,OK pO⟩
    have e:P b p=actualFillingDoubleIncl (fun q:K=>d q.val) b u:=pin b p pO
    have xu:x.val.2=u:=by
      rw [←eq,e]
      rfl
    have keepX:x.val.2∉R.baseClosed:=xu.symm ▸ keep p pO
    have actual(s:ℝ)(ss:s∈Icc δ 1):=
      W.actualTrueRankOnTheUnchangedPhysicalRoom old terminal s ss (j x) x (J x) keepX (small x.val.2)
    refine ⟨?_,?_⟩
    · rw [same 1 W.one,cj]
      exact (actual 1 W.one).1
    · intro s ss
      rw [same s ss,same 1 W.one,cj]
      exact (actual s ss).2
  have whole(b:Bool):=c30rTod5_the_actual_old_retained_copy_and_its_true_core_ranks_supply_the_same_original_two_way_paths_in_the_entire_positive_band
    A' F D' δ U he hq time D1 (dt 0) cross (frames 0) joint lor M cc
    (fun s p y=>Uread s p y) atOne core (P b q₀) (oldCore b) (rank b)
  have timeSame:|W.time xl.val|+|W.time xr.val|=T₀:=by
    change |W.time xl.val|+|W.time xr.val|=|(D.product.symm xl).1|+|(D.product.symm xr).1|
    have read(x:H.actualOutsideOpen):W.time x.val=(D.product.symm x).1:=by
      have er:=W.timeRead (D.product.symm x).1 (D.product.symm x).2
      rw [Prod.mk.eta,D.product.apply_symm_apply] at er
      exact er
    rw [read xl,read xr]
  constructor
  · intro b s
    rw [←ref b]
    exact (whole b s).1
  · intro b s x xU
    have qO:x.val∈O:=UO xU
    have inK:D.product (0,x.val)∈K₀:=⟨x.val,xU,rfl⟩
    have xeq:(oldCore b).q (D.product (0,x.val)).val=actualFillingDoubleIncl (fun q:K=>d q.val) b x:=by
      rw [corbit b,c30rTod5OriginalRetainedProductPoint_on_original_exterior,D.orbit]
      exact pin b x.val qO
    have eq:= (whole b s).2 _ ⟨D.product (0,x.val),inK,xeq⟩
    rw [←timeSame]
    simpa only [ctime b,ref b,xl,xr] using eq
end
end OriginalClockPath

open Set Filter Function MeasureTheory TopologicalSpace Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open Tod3.SpinClifford Tod3.SpinWeak Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
universe uM uS uI uY uT uE
variable {M:Type uM}{S:Type uS}{T:Type uT}{E:Type uE}{I:Type uI}
  [TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [NormedAddCommGroup E][NormedSpace ℝ E][Fintype I]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
  {D:RestActualOriginalPhysicalEndReceipt H τ}{Qe:ActualNormalizedErnstPotentials H}
variable {Y:I→Type uY}[∀i,TopologicalSpace (Y i)]
  {e:∀i,OpenPartialHomeomorph (C30RBase H) (ℝ×Y i)} {b:I→ℝ}{φ:I→ℝ→ℝ}
variable {K:Set (C30RBase H)} {dₖ:C30RBase H→ℝ}
/-- The plateau used below is exactly the one provided by each real chosen radius,
for any base space.  In particular it has no dependence on the filling graph,
the timelike paths, or the subsequently selected equation parameter. -/
theorem c30rTod6_the_original_clipped_radial_function_of_this_actual_truncation_is_one_on_its_whole_early_plateau
    {Q:Type*}[TopologicalSpace Q]{J:Type*}[Fintype J]{Yb:J→Type*}[∀j,TopologicalSpace (Yb j)]
    (e:∀j,OpenPartialHomeomorph Q (ℝ×Yb j))(c:J→ℝ)(φ:J→ℝ→ℝ)
    (X:C30RTod5SamePhysicalCutRadius e c φ):
    ∀j q,q∈(e j).source→1≤φ j ((e j q).1)→X.radius q=1:=by
  intro j q hq h
  rw [X.exactClippedRadius j q hq,min_eq_left (h.trans (le_max_right _ _))]

/-- The early window and the two original physical events are fixed before the
late cutoff tables, the positive band and its solution.  The *actual* retained
map is the only open room needed: the signed switch is absent on its entire
source by the original clipping law.  The same native positive page then
has two real timelike chains, and every graph normalized at any point of the
prescribed compact has height bounded by twice this fixed original time.
The negative sheet is not used to prove the positive height bound. -/
theorem c30rTod6_the_whole_real_positive_page_of_any_chosen_sharp_filling_carries_its_fixed_original_two_event_paths_and_bounds_every_recentered_root_on_the_same_physical_compact
    (dC:Continuous dₖ)
    (plateau:∀i q,q∈(e i).source→1≤φ i ((e i q).1)→dₖ q=1)
    (A:ActualFillingOriginalInteriorAndTerminalCharts (fun q:K=>dₖ q.val) (C30RBase H) T E)
    (L:(ℝ×E)≃L[ℝ]SpaceModel)(R:C30RTod5ActualSameTruncationShellRoster A L I)
    (δ:ℝ)(dp:0≤δ)(W:C30RTod5PhysicalEndModelsForTheSameRadialRoster D Qe A L R (Icc δ 1))
    (old:Bool×(C30RBase H))(terminal:T)
    (P:OpenPartialHomeomorph (C30RBase H) (ActualFillingDouble (fun q:K=>dₖ q.val)))
    (xc:CompactSpace (ActualFillingDouble (fun q:K=>dₖ q.val)))
    (xn:ConnectedSpace (ActualFillingDouble (fun q:K=>dₖ q.val)))
    (xt:T2Space (ActualFillingDouble (fun q:K=>dₖ q.val)))
    (xs:SecondCountableTopology (ActualFillingDouble (fun q:K=>dₖ q.val)))
    (ret:P.source⊆K)
    (pin:∀q (qp:q∈P.source),P q=actualFillingDoubleIncl (fun q:K=>dₖ q.val) true ⟨q,ret qp⟩)
    (depth:∀q∈P.source,∀i,q∈(e i).source→(e i q).1<b i)
    (radial:∀i,StrictAnti (φ i) ∧ φ i (b i)=1)
    (side:∀i,R.side i=Subtype.val ⁻¹' (e i).source)(switch:∀i,R.hiOpen i<1)
    (raw:∀x∈H.outside,c30rOriginalF H x<1)
    (U₀:Set (C30RBase H))(z:SpaceModel)
    (core:C30RTod5FixedOriginalCausalWindow H z (c30rTod5FixedOriginalZeroCore D U₀))
    (UO:U₀⊆P.source)
    (tube:∀x (p:x∈core.tube),H.actualOrbitProjection ⟨x,core.exterior p⟩∈P.source)
    (zD:H.selectedEnd.ι z∈H.outside)
    (zO:H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩∈P.source)
    (calm:let q:=H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩
       let x:=(D.product (0,q)).val
       H.g x (H.T x) (H.T x)<0):
    let d:K→ℝ:=fun q=>dₖ q.val
    let V:=ActualFillingDouble d
    let C:=A.closedWrittenDoubleCover.repackNative L
    let _ : ChartedSpace SpaceModel V:=C.sameChartedSpace d
    let Z:=W.actualWholePhysicalFill old terminal
    let q₀:=H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩
    let q (hand:Bool):V:=actualFillingDoubleIncl d hand ⟨q₀,ret zO⟩
    let xl:H.actualOutsideOpen:=⟨H.flow.eval core.a (H.selectedEnd.ι z),H.outside_stationary core.a zD⟩
    let xr:H.actualOutsideOpen:=⟨H.flow.eval core.b (H.selectedEnd.ι z),H.outside_stationary core.b zD⟩
    let T₀:=|(D.product.symm xl).1|+|(D.product.symm xr).1|
    ∀(j:V→C30RTod5SignedFillIndex H T)(J:∀x,x∈(C.chart (j x)).source)
      (A':ActualSpatialMetricAtlas V)(F:C30RTod5ActualSameFillingSharpFamily A')
      (U:∀s:Icc δ (1:ℝ),C30RTod5PhysicalFutureAffineColumn A' F s.val),
      (∀p,A'.chart p=C.chart (j p))→
      (∀s∈Icc δ (1:ℝ),∀p y,F.G s p y=Z.actualTensor s (j p) y)→
      (∀p i j,ContDiffOn ℝ ∞ (fun z:ℝ×SpaceModel=>F.G z.1 p z.2 i j) (Icc δ 1×ˢ(A'.chart p).target))→
      (∀s∈Icc δ 1,∀p y,y∈(A'.chart p).target→∃J:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀u v,actualFillingPair4 (F.G s p y) u v=graphMinkowskiPair (J u) (J v))→
      (∀s:Icc δ (1:ℝ),∀p y,(U s).v p y=
         (1-R.observerJoinCoefficient ((A'.chart p).symm y)) • c30rTod5ActualUnitTimeSpatialColumn (F.G 1 p y)+
         R.observerJoinCoefficient ((A'.chart p).symm y) • c30rTod5ActualUnitTimeSpatialColumn (F.G s.val p y))→
      (∀p y,y∈(A'.chart p).target→Continuous (fun s:Icc δ (1:ℝ)=>(U s).v p y))→
      (∀hand:Bool,∀s:Icc δ (1:ℝ),let p:=q hand;let y:=A'.chart p p
         let G:=(F.nativeSharp s.val).metricAt 0 p;let z':=actualFillingNativeADMRead p y
         let v:=actualAxisRepack.symm ((1:ℝ),(0:SpaceModel));let w:=actualAxisRepack.symm ((1:ℝ),(U s).v p y)
         chartB G z' v v<0 ∧ chartB G z' v w<0) ∧
      (∀hand:Bool,∀s:Icc δ (1:ℝ),∀p:K,p.val∈U₀→
         let x:=actualFillingDoubleIncl d hand p
         C30RTod5TrueSharpFilledTimelikeChain A' F s.val (U s) (-T₀,q hand) (0,x) ∧
         C30RTod5TrueSharpFilledTimelikeChain A' F s.val (U s) (0,x) (T₀,q hand)) ∧
      ∀(s:Icc δ (1:ℝ))(site:(C30RBase H)),site∈U₀→∀u:V→ᵇℝ,
       C30RTod5ActualNormalizedSharpZero F (P site) s.val u→∀p∈U₀,|u (P p)|≤2*T₀:=by
  classical
  intro d V C cs Z q₀ q xl xr T₀
  letI:ChartedSpace SpaceModel V:=cs
  letI:IsManifold CutModel ∞ V:=C.sameDoubleIsManifold d
  letI:T2Space (C30RBase H):=H.actualOutsideOrbitT2
  letI:SecondCountableTopology (C30RBase H):=H.actualOutsideOrbitSecondCountable
  letI:CompactSpace V:=xc
  letI:ConnectedSpace V:=xn
  letI:T2Space V:=xt
  letI:SecondCountableTopology V:=xs
  have keep(q:(C30RBase H))(qp:q∈P.source):(⟨q,ret qp⟩:K)∉R.baseClosed:=by
    intro bad
    obtain ⟨i,mem,lehi⟩:=mem_iUnion.mp bad
    rw [side i] at mem
    have qi:q∈(e i).source:=mem
    have earlier:=(depth q qp i qi)
    have ph:1≤φ i ((e i q).1):=(radial i).2.ge.trans ((radial i).1.antitone earlier.le)
    have dOne:dₖ q=1:=plateau i q qi ph
    change dₖ q≤R.hi i at lehi
    rw [dOne] at lehi
    exact ((R.hiLtOpen i).trans (switch i)).not_ge lehi
  intro j J A' F U cj same joint lor obs uc
  have actual:=fixedTruePathsInTheSelectedFilling6 (K:=K) (d:=dₖ) (D:=D) (Qe:=Qe) (R:=R) δ dp W old terminal
    (inferInstance:CompactSpace V) (inferInstance:ConnectedSpace V) (inferInstance:T2Space V)
    (inferInstance:SecondCountableTopology V) dC raw U₀ z core P.source P.open_source ret UO keep tube zD zO calm j J A' F U cj same joint lor obs uc
  refine ⟨actual.1,actual.2,?_⟩
  intro s site siteU u root p pU
  have he(x:V):ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A'.chart x).symm (A'.chart x).target:=by
    apply contMDiffOn_symm_of_mem_maximalAtlas
    rw [cj x]
    exact IsManifold.subset_maximalAtlas (I:=CutModel) (n:=∞) ⟨j x,rfl⟩
  let x₀:=q true
  let y:=A'.chart x₀ x₀
  let G:=(F.nativeSharp s.val).metricAt 0 x₀
  let z':=actualFillingNativeADMRead x₀ y
  let V₀:=actualAxisRepack.symm ((1:ℝ),(U s).v x₀ y)
  have eq0:actualAxisRepack.symm ((1:ℝ),(0:SpaceModel))=eAxis 0:=by
    apply actualAxisRepack.injective
    rw [actualAxisRepack.apply_symm_apply,actual_axisRepack_axis0]
  have sign:=actual.1 true s
  change chartB G z' (actualAxisRepack.symm ((1:ℝ),(0:SpaceModel))) (actualAxisRepack.symm ((1:ℝ),(0:SpaceModel)))<0 ∧
    chartB G z' (actualAxisRepack.symm ((1:ℝ),(0:SpaceModel))) V₀<0 at sign
  rw [eq0] at sign
  have sy:(G z').transpose=G z':=by
    have read:G z'=F.G s.val x₀ y:=F.nativeSharpReadsAllOriginalMetricSlots s.val 0 x₀ y
    rw [read]
    exact F.symmetric s.val x₀ y ((A'.chart x₀).map_source (A'.memSource x₀))
  have sw:chartB G z' V₀ (eAxis 0)=chartB G z' (eAxis 0) V₀:=
    c30rLead14_written_symm_of_same_matrix G z' V₀ (eAxis 0) (fun i j=>(congrArg (fun m:Matrix Ix4 Ix4 ℝ=>m i j) sy).symm)
  have initial:∃x:V,
       let y':=A'.chart x x;let G':=(F.nativeSharp s.val).metricAt 0 x;let z'':=actualFillingNativeADMRead x y'
       let W':=actualAxisRepack.symm ((1:ℝ),(U s).v x y')
       chartB G' z'' (eAxis 0) (eAxis 0)<0 ∧ chartB G' z'' W' (eAxis 0)<0:=
    ⟨x₀,sign.1,sw.trans_lt sign.2⟩
  obtain ⟨zero,smooth,paid⟩:=F.the_same_normalized_sharp_zero_pays_every_native_room_input (P site) s.val u he root
  have ur(x:V):ContDiffOn ℝ 2 (u∘(A'.chart x).symm) (A'.chart x).target:=(smooth x).of_le (by simp)
  have orient:=c30rTod5_one_actual_future_physical_column_orients_every_true_sharp_path_from_the_same_positive_graph A' F s.val (U s) u ur (paid 0).1 (lor s.val s.property) initial
  let h:=fun w:ℝ×V=>w.1-u w.2
  have mono {a b:ℝ×V}(K:C30RTod5TrueSharpFilledTimelikeChain A' F s.val (U s) a b):h a≤h b:=by
    induction K with
    | refl=>rfl
    | tail _ piece ih=>
      obtain ⟨t⟩:=piece
      exact ih.trans (c30rTod5_the_actual_sharp_graph_clock_is_monotone_on_one_true_filled_timed_piece A' F s.val (U s) u u.continuous ur orient t)
  have bound(x:(C30RBase H))(xu:x∈U₀):|u (P x)-u x₀|≤T₀:=by
    obtain ⟨a,b⟩:=actual.2 true s (⟨x,ret (UO xu)⟩:K) xu
    have le₁:=mono a
    have le₂:=mono b
    change -T₀-u x₀≤0-u (actualFillingDoubleIncl d true (⟨x,ret (UO xu)⟩:K)) at le₁
    change 0-u (actualFillingDoubleIncl d true (⟨x,ret (UO xu)⟩:K))≤T₀-u x₀ at le₂
    rw [pin x (UO xu)]
    exact abs_le.mpr ⟨by linarith only [le₁,le₂],by linarith only [le₁,le₂]⟩
  have ref:|u x₀|≤T₀:=by
    have rs:=bound site siteU
    change u (P site)=0 at zero
    rw [zero,zero_sub,abs_neg] at rs
    exact rs
  calc
    |u (P p)|=|(u (P p)-u x₀)+u x₀|:=by rw [sub_add_cancel]
    _≤|u (P p)-u x₀|+|u x₀|:=abs_add_le _ _
    _≤T₀+T₀:=add_le_add (bound p pU) ref
    _=2*T₀:=by ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_whole_real_positive_page_of_any_chosen_sharp_filling_carries_its_fixed_original_two_event_paths_and_bounds_every_recentered_root_on_the_same_physical_compact

#print axioms EMClassification.Tod4.c30rTod6_the_original_clipped_radial_function_of_this_actual_truncation_is_one_on_its_whole_early_plateau
