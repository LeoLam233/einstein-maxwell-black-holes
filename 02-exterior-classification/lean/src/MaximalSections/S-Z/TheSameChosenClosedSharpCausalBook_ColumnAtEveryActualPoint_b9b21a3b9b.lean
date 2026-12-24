import C30RTod5TheSameActuallySolvedOriginalFillingRetainsTheTrueCompleteTwoWayPhysicalPathBookOnBothCopiesAndAcrossEachSignedBandR3
import C30RTod5TheSameOriginalSharpObserversCarryTheirCanonicalFutureColumnContinuouslyInTheActualParameter
import C30RTod5TheSameActualRetainedOldPhysicalCopyOwnsItsTwoWayTrueCorePathsForTheWholePositiveSharpFamilyR2
import C30RTod5TheLiteralOriginalCanonicalMetricInItsOwnUnchangedStationaryRoomSuppliesTheActualOldNormAndWholeRankFamily

namespace EMClassification.Tod4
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

set_option maxHeartbeats 0 in
/-- Select the actual sharp atlas once, independently of a normalized
height. Its real original causal carriers have the same two-way time
limit on both unchanged exterior copies for every parameter. The
auxiliary old ADM problem is read from the endpoint of this same F. -/
theorem c30rTod5_one_actual_sharp_filling_keeps_its_two_copy_causal_core_and_its_literal_continuous_future_affine_column
    (δ:ℝ)(δ0:0≤δ)
    (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster D Qe A L R (Icc δ 1))
    (old:Bool×C30RBase H)(terminal:T)
    (xc:CompactSpace X)(xn:ConnectedSpace X)(xt:T2Space X)(xs:SecondCountableTopology X)
    (dC:Continuous d)
    (gap:∀x∈H.outside,c30rOriginalF H x<1)
    (buffer:∀l,IsClosed {q:K | q∈R.side l ∧ d q.val≤R.observerBufferRadius l})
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
    let B₀:=|W.time (H.flow.eval core.a (H.selectedEnd.ι z))|+|W.time (H.flow.eval core.b (H.selectedEnd.ι z))|
    ∃ (j:X→C30RTod5SignedFillIndex H T)(J:∀x,x∈(C.chart (j x)).source),
      let A':=((Z.originalReferenceBookWithin W.one).asPrescribedStationaryCoordinateBook j J).ownSpatialAtlas
      ∃ (F:C30RTod5ActualSameFillingSharpFamily A')
        (U:∀s:Icc δ (1:ℝ),C30RTod5PhysicalFutureAffineColumn A' F s.val)
        (D':ActualFillingNativeADMAtlas A'),
      (∀p,A'.chart p=C.chart (j p)) ∧
      (∀ (p:K) (b:Bool),0<d p.val→j (actualFillingDoubleIncl (fun q:K=>d q.val) b p)=.inl (b,p.val)) ∧
      (∀s∈Icc δ (1:ℝ),∀p y,F.G s p y=Z.actualTensor s (j p) y) ∧
      (∀p i j,ContDiffOn ℝ ∞ (fun w:ℝ×SpaceModel=>F.G w.1 p w.2 i j) (Icc δ 1×ˢ(A'.chart p).target)) ∧
      (∀s∈Icc δ 1,∀p y,y∈(A'.chart p).target→∃J:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
          ∀u v,actualFillingPair4 (F.G s p y) u v=graphMinkowskiPair (J u) (J v)) ∧
      (∀p y,y∈(A'.chart p).target→((F.G 1 p y)⁻¹) 0 0<0) ∧
      (∀p y,D'.metricAt 1 p (actualFillingNativeADMRead p y)=F.G 1 p y) ∧
      (∀μ p y,y∈(A'.chart p).target→((D'.metricAt μ p (actualFillingNativeADMRead p y))⁻¹) 0 0<0) ∧
      (∀p y,y∈(A'.chart p).target→∀i:Ix3,((D'.metricAt 0 p (actualFillingNativeADMRead p y))⁻¹) i.succ 0=0) ∧
      (∀μ p y,y∈(A'.chart p).target→∃J:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
          ∀u v,actualFillingPair4 (D'.metricAt μ p (actualFillingNativeADMRead p y)) u v=graphMinkowskiPair (J u) (J v)) ∧
      (∀ b:Bool,∀s:Icc δ (1:ℝ),
        let p:=q b
        let y:=A'.chart p p
        let G:=(F.nativeSharp s.val).metricAt 0 p
        let z:=actualFillingNativeADMRead p y
        let v:=actualAxisRepack.symm ((1:ℝ),(0:SpaceModel))
        let w:=actualAxisRepack.symm ((1:ℝ),(U s).v p y)
        chartB G z v v<0 ∧ chartB G z v w<0) ∧
      (∀ b:Bool,∀s:Icc δ (1:ℝ),∀p:K,p.val∈U₀→
        let x:=actualFillingDoubleIncl (fun q:K=>d q.val) b p
        C30RTod5TrueSharpFilledTimelikeChain A' F s.val (U s) (-B₀,q b) (0,x) ∧
        C30RTod5TrueSharpFilledTimelikeChain A' F s.val (U s) (0,x) (B₀,q b)) ∧
      (∀s:Icc δ (1:ℝ),∀p y,(U s).v p y=
        (1-R.observerJoinCoefficient ((A'.chart p).symm y)) • c30rTod5ActualUnitTimeSpatialColumn (F.G 1 p y)+
          R.observerJoinCoefficient ((A'.chart p).symm y) • c30rTod5ActualUnitTimeSpatialColumn (F.G s.val p y)) ∧
      ∀p y,y∈(A'.chart p).target→Continuous (fun s:Icc δ (1:ℝ)=>(U s).v p y):=by
  classical
  intro C cs Z q₀ q T₀
  letI:ChartedSpace SpaceModel X:=cs
  letI:IsManifold CutModel ∞ X:=C.sameDoubleIsManifold (fun q:K=>d q.val)
  letI:CompactSpace X:=xc
  letI:ConnectedSpace X:=xn
  letI:T2Space X:=xt
  letI:SecondCountableTopology X:=xs
  letI:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
  letI:T2Space (C30RBase H):=H.actualOutsideOrbitT2
  obtain ⟨j,J,jOriginal⟩:=c30rTod5_the_true_signed_filling_provides_one_center_selection_preserving_both_original_copies A L
      (fun q Q=>W.nativeEnter q.val q Q (mem_extChartAt_source q.val))
  let A':=((Z.originalReferenceBookWithin W.one).asPrescribedStationaryCoordinateBook j J).ownSpatialAtlas
  have small:∀q:K,c30rOriginalF H (D.product (0,q.val)).val<1:=fun q=>gap _ (D.product (0,q.val)).property
  obtain ⟨F,cj,same,joint,lor,cc,orient⟩:=
    W.oneActualFutureColumnWithContinuousParameterOnTheSameSelectedSharpGraphAtlas δ old terminal small buffer j J
  choose U' Uread using orient
  let U:=fun s:Icc δ (1:ℝ)=>U' s.val s.property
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
    (fun s p y=>Uread s.val s.property p y) atOne core (P b q₀) (oldCore b) (rank b)
  refine ⟨j,J,F,U,D',cj,jOriginal,same,joint,lor,time,D1,dt,cross,frames,?_,?_,(fun s p y=>Uread s.val s.property p y),?_⟩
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
    simpa only [ctime b,ref b,T₀] using eq
  · intro p y Y
    have C₀:ContinuousOn (fun s:ℝ=>M s p y) (Icc δ (1:ℝ)):=cc p y Y
    have h:Continuous (fun s:Icc δ (1:ℝ)=>M s.val p y):=
      continuousOn_iff_continuous_restrict.mp C₀
    have sameU:(fun s:Icc δ (1:ℝ)=>(U s).v p y)=(fun s:Icc δ (1:ℝ)=>M s.val p y):=
      funext (fun s=>Uread s.val s.property p y)
    exact sameU.symm ▸ h

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_actual_sharp_filling_keeps_its_two_copy_causal_core_and_its_literal_continuous_future_affine_column
