import C30RTod5TheOriginalCausalDiamondKeepsItsActualCurvesOnEitherRegisteredUnchangedPageThroughTheWholePositiveSharpBandR3
import C30RTod5TheSameOldFuturePathRemainsStrictlyTimelikeWithTheMovingPhysicalObserverBeforeAnySharpGraphR2
import C30RTod5TheSameTwoWaySharpPathsAtOneActuallySolveTheOldADMShiftAndProduceTheSeedOfThatExactPositiveFillingR3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux Tod3.StationaryTransform
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M B S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S]
  [TopologicalSpace B][ChartedSpace SpaceModel B][T2Space B][PreconnectedSpace B][Nonempty B]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][IsManifold CutModel ∞ B]
  {H:ClassificationInput (M:=M) (S:=S)}

set_option maxHeartbeats 0 in
/-- The true old retained copy already records its own physical time
derivative and the intrinsic old cone at every point of its original
causal tube. The genuine continuously oriented sharp rank family
transports those velocities on this same copy at every parameter.
In particular the actual core paths do not require a new foliation
or a positive-parameter graph as input. -/
theorem c30rTod5_the_actual_old_retained_copy_and_its_true_core_ranks_supply_the_same_original_two_way_paths_in_the_entire_positive_band
 (A:ActualSpatialMetricAtlas B)(F:C30RTod5ActualSameFillingSharpFamily A)(D:ActualFillingNativeADMAtlas A)
 (δ:ℝ)(Q:∀s:Icc δ (1:ℝ),C30RTod5PhysicalFutureAffineColumn A F s.val)
 (he:∀p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
 (hq:∀p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
 (time:∀p y,y∈(A.chart p).target→((F.G 1 p y)⁻¹) 0 0<0)
 (one:∀p y,D.metricAt 1 p (actualFillingNativeADMRead p y)=F.G 1 p y)
 (dt:∀p y,y∈(A.chart p).target→((D.metricAt 0 p (actualFillingNativeADMRead p y))⁻¹) 0 0<0)
 (cross:∀p y,y∈(A.chart p).target→∀i:Ix3,((D.metricAt 0 p (actualFillingNativeADMRead p y))⁻¹) i.succ 0=0)
 (oldframe:∀p y,y∈(A.chart p).target→∃J:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
   ∀u v,actualFillingPair4 (D.metricAt 0 p (actualFillingNativeADMRead p y)) u v=graphMinkowskiPair (J u) (J v))
 (joint:∀p i j,ContDiffOn ℝ ∞ (fun z:ℝ×SpaceModel=>F.G z.1 p z.2 i j) (Icc δ 1×ˢ(A.chart p).target))
 (lor:∀s∈Icc δ 1,∀p y,y∈(A.chart p).target→∃J:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
   ∀u v,actualFillingPair4 (F.G s p y) u v=graphMinkowskiPair (J u) (J v))
 (U:ℝ→B→SpaceModel→SpaceModel)
 (Ucont:∀p y,y∈(A.chart p).target→ContinuousOn (fun s=>U s p y) (Icc δ 1))
 (Uread:∀s:Icc δ (1:ℝ),∀p y,(Q s).v p y=U s.val p y)
 (Uone:∀p y,U 1 p y=c30rTod5ActualUnitTimeSpatialColumn (F.G 1 p y))
 {z₀:SpaceModel}{K:Set H.outside}(W:C30RTod5FixedOriginalCausalWindow H z₀ K)
 (p₀:B)
 (R:C30RLead14RetainedPhysicalCopy H z₀ W.a W.b W.tube K (c30rTod5ActualIntrinsicOldADMLapse A D)
   (c30rTod5ActualIntrinsicOldADMSpatialMetric A D) (c30rTod5ActualIntrinsicOldADMShift A D) p₀)
 (physical:∀p∈insert p₀ (R.q '' W.tube),
   let y:=A.chart p p
   sharpNorm (F.G 1 p y) stationTime<1 ∧
   ∀s∈Icc δ 1,∃ (a ℓ:ℝ),0<a∧ℓ∈Icc (0:ℝ) 1∧F.G s p y=horizontalSharpMetric (F.G 1 p y) stationTime ℓ a):
 let a:=R.τ (H.flow.eval W.a (H.selectedEnd.ι z₀))
 let b:=R.τ (H.flow.eval W.b (H.selectedEnd.ι z₀))
 let T:=|a|+|b|
 ∀s:Icc δ (1:ℝ),
  (let y:=A.chart p₀ p₀
   let G:=(F.nativeSharp s.val).metricAt 0 p₀
   let z:=actualFillingNativeADMRead p₀ y
   let v:=actualAxisRepack.symm ((1:ℝ),(0:SpaceModel))
   let w:=actualAxisRepack.symm ((1:ℝ),(Q s).v p₀ y)
   chartB G z v v<0 ∧ chartB G z v w<0) ∧
  ∀x∈(fun q:H.outside=>R.q q.val) '' K,
    C30RTod5TrueSharpFilledTimelikeChain A F s.val (Q s) (-T,p₀) (0,x) ∧
    C30RTod5TrueSharpFilledTimelikeChain A F s.val (Q s) (0,x) (T,p₀):=by
 intro a b T
 let α:=c30rTod5ActualIntrinsicOldADMLapse A D
 let h:=c30rTod5ActualIntrinsicOldADMSpatialMetric A D
 let Z:=c30rTod5ActualIntrinsicOldADMShift A D
 obtain ⟨_,_,old⟩:=c30rTod5_the_same_true_filling_produces_its_actual_intrinsic_ADM_path_fields_and_exact_graph_pair
   A D he hq oldframe dt cross
 have carry (p:B)(pp:p∈insert p₀ (R.q '' W.tube))(u:ℝ×SpaceModel)(u0:0<u.1)
      (oldv:filledADMShiftPair (α p) (h p) (Z p) 1 u u<0)(s:Icc δ (1:ℝ)):
      let y:=A.chart p p
      let G:=(F.nativeSharp s.val).metricAt 0 p
      let z:=actualFillingNativeADMRead p y
      let v:=actualAxisRepack.symm (u.1,(mfderiv CutModel 𝓘(ℝ,SpaceModel) (A.chart p) p) u.2)
      let w:=actualAxisRepack.symm ((1:ℝ),(Q s).v p y)
      chartB G z v v<0∧chartB G z v w<0:=by
   intro y G z v w
   have Ys:y∈(A.chart p).target:=(A.chart p).map_source (A.memSource p)
   have same (i j:Ix4):ContinuousOn (fun r=>F.G r p y i j) (Icc δ 1):=
     (joint p i j).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
       (fun r R=>⟨R,Ys⟩)
   have eq:D.metricAt 1 p z=(F.nativeSharp 1).metricAt 0 p z:=
     (one p y).trans (F.nativeSharpReadsAllOriginalMetricSlots 1 0 p y).symm
   have V:chartB ((F.nativeSharp 1).metricAt 0 p) z v v<0:=by
     have g:=old p 1 u u
     change _=chartB (D.metricAt 1 p) z v v at g
     have val:chartB (D.metricAt 1 p) z v v=chartB ((F.nativeSharp 1).metricAt 0 p) z v v:=by
       simp only [chartB_eval,eq]
     exact val.symm.trans_lt (g.symm.trans_lt oldv)
   exact c30rTod5_each_true_old_retained_future_velocity_keeps_both_signs_in_the_same_moving_actual_sharp_family
     A F δ s.val s.property (fun r R=>Q ⟨r,R⟩) p y Ys (fun r=>U r p y)
     (Ucont p y Ys) (fun r R=>Uread ⟨r,R⟩ p y) (Uone p y) same lor
     (physical p pp).2 (physical p pp).1 (time p y Ys) u.1 _ u0 V
 have atRef (s:Icc δ (1:ℝ)):
      let y:=A.chart p₀ p₀
      let G:=(F.nativeSharp s.val).metricAt 0 p₀
      let z:=actualFillingNativeADMRead p₀ y
      let v:=actualAxisRepack.symm ((1:ℝ),(0:SpaceModel))
      let w:=actualAxisRepack.symm ((1:ℝ),(Q s).v p₀ y)
      chartB G z v v<0 ∧ chartB G z v w<0:=by
   intro y G z v w
   have geom:=carry p₀ (mem_insert p₀ _) ((1:ℝ),(0:SpaceModel)) zero_lt_one R.wait s
   let J:=mfderiv CutModel 𝓘(ℝ,SpaceModel) (A.chart p₀) p₀
   change chartB G z (actualAxisRepack.symm (1,J 0)) (actualAxisRepack.symm (1,J 0))<0 ∧
     chartB G z (actualAxisRepack.symm (1,J 0)) w<0 at geom
   rw [map_zero] at geom
   exact geom
 have native:=c30rTod5_one_retained_original_causal_window_gives_all_its_genuine_two_way_core_paths_in_the_same_closed_sharp_family
   A F δ Q W R.τ R.q p₀ R.τC R.qC R.τD R.qD hq (by
     intro s x hx v hv
     let q:=R.q x
     let u:ℝ×SpaceModel:=(actualStationaryRealTangent (mfderiv STModel RModel R.τ x v),
       mfderiv STModel CutModel R.q x v)
     have pay:=R.physical x hx v hv
     have qp:q∈insert p₀ (R.q '' W.tube):=mem_insert_of_mem _ ⟨x,hx,rfl⟩
     have geom:=carry q qp u pay.1 pay.2 s
     exact ⟨q,A.memSource q,geom.1,geom.2⟩) R.sameZero R.ref₀ R.ref₁ atRef
 exact fun s=>⟨atRef s,native s⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_old_retained_copy_and_its_true_core_ranks_supply_the_same_original_two_way_paths_in_the_entire_positive_band
