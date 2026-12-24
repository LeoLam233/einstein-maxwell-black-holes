import C30RTod5OneRealCausalCoreAndItsActualOuterBridgeAssembleAllTwoWayPathsOfTheSameClosedSharpFilling
import C30RTod5TheActualOldFillProducesItsOwnMaximalSeedFromTheFixedPhysicalZeroCoreAndSignedEndBandsR6

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M B S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S]
  [TopologicalSpace B][ChartedSpace SpaceModel B][T2Space B][PreconnectedSpace B]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][IsManifold CutModel ∞ B]
  {H:ClassificationInput (M:=M) (S:=S)}

set_option maxHeartbeats 0 in
/-- A timelike segment of the fixed original causal diamond is not
replaced by an arbitrary path as the parameter varies. The same
curve, actual clock, orbit copy and physical differential furnish
the native true graph path on the selected filled page. -/
theorem c30rTod5_each_actual_original_diamond_curve_is_read_as_its_own_true_timed_piece_in_the_same_sharp_copy
 (A:ActualSpatialMetricAtlas B)(F:C30RTod5ActualSameFillingSharpFamily A)
 (s:ℝ)(Q:C30RTod5PhysicalFutureAffineColumn A F s)
 (O:Set M)(t:M→ℝ)(X:M→B)(tc:ContinuousOn t O)(xc:ContinuousOn X O)
 (td:∀x∈O,MDifferentiableAt STModel RModel t x)
 (xd:∀x∈O,MDifferentiableAt STModel CutModel X x)
 (hq:∀p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
 (read:∀x∈O,∀v:TVec x,FutureTimelike H.g H.timeDirection x v→∃p,
   let y:=A.chart p (X x)
   let G:=(F.nativeSharp s).metricAt 0 p
   let z:=actualFillingNativeADMRead p y
   let U:=actualAxisRepack.symm (actualStationaryRealTangent (mfderiv STModel RModel t x v),
     (mfderiv CutModel 𝓘(ℝ,SpaceModel) (A.chart p) (X x)) (mfderiv STModel CutModel X x v))
   let W:=actualAxisRepack.symm ((1:ℝ),Q.v p y)
   X x∈(A.chart p).source ∧ chartB G z U U<0 ∧ chartB G z U W<0)
 {a b:M}(P:actualGraphTrueTimelikeConnectsOn H.g H.timeDirection O a b):
 C30RTod5TrueSharpFilledTimelikeChain A F s Q (t a,X a) (t b,X b):=by
 have piece{a b:M}(P:actualGraphTrueTimelikePieceOn H.g H.timeDirection O a b):
     Nonempty (C30RTod5SharpFilledTimedPathPiece A F s Q (t a,X a) (t b,X b)):=by
   obtain ⟨c,ca,cb,cm,cc,cv⟩:=P
   let q:=fun r=>(t (c r),X (c r))
   refine ⟨{ c := q
             continuity := (tc.comp cc cm).prodMk (xc.comp cc cm)
             first := congrArg (fun x:M=>(t x,X x)) ca
             last := congrArg (fun x:M=>(t x,X x)) cb
             native := ?_ }⟩
   intro r R
   have xO:c r∈O:=cm (Ioo_subset_Icc_self R)
   obtain ⟨cD,vt⟩:=cv r R
   obtain ⟨p,pX,neg,hand⟩:=read (c r) xO (velocity c r) vt
   let e:=A.chart p
   have eD:MDifferentiableAt CutModel 𝓘(ℝ,SpaceModel) e (X (c r)):=
     ((hq p).contMDiffAt (e.open_source.mem_nhds pX)).mdifferentiableAt (by simp)
   have TD:=td (c r) xO
   have XD:=xd (c r) xO
   have T' : DifferentiableAt ℝ (t∘c) r:=mdifferentiableAt_iff_differentiableAt.mp (TD.comp r cD)
   have YD:MDifferentiableAt STModel 𝓘(ℝ,SpaceModel) (e∘X) (c r):=eD.comp (c r) XD
   have F':DifferentiableAt ℝ (e∘X∘c) r:=
     mdifferentiableAt_iff_differentiableAt.mp (YD.comp r cD)
   have calcT:=congrArg (fun h:TangentSpace RModel r→L[ℝ]TangentSpace RModel (t (c r))=>
       actualStationaryRealTangent (h (1:ℝ))) (mfderiv_comp r TD cD)
   rw [mfderiv_eq_fderiv] at calcT
   have time':deriv (t∘c) r=actualStationaryRealTangent (mfderiv STModel RModel t (c r) (velocity c r)):=
     T'.hasFDerivAt.hasDerivAt.deriv.symm.trans calcT
   have xvel:fderiv ℝ (e∘X∘c) r 1=
     (mfderiv CutModel 𝓘(ℝ,SpaceModel) e (X (c r))) (mfderiv STModel CutModel X (c r) (velocity c r)):=by
     change fderiv ℝ ((e∘X)∘c) r 1=_
     rw [←mfderiv_eq_fderiv, mfderiv_comp r YD cD, mfderiv_comp (c r) eD XD]
     rfl
   refine ⟨p,pX,T',F',?_⟩
   dsimp only [q]
   change let y:=e (X (c r))
      let G:=(F.nativeSharp s).metricAt 0 p
      let z:=actualFillingNativeADMRead p y
      let u:=actualAxisRepack.symm (deriv (t∘c) r,fderiv ℝ (e∘X∘c) r 1)
      let v:=actualAxisRepack.symm ((1:ℝ),Q.v p y)
      chartB G z u u<0 ∧ chartB G z u v<0
   rw [time',xvel]
   exact ⟨neg,hand⟩
 induction P with
 | single J => exact Relation.ReflTransGen.single (piece J)
 | tail _ J ih => exact ih.tail (piece J)

set_option maxHeartbeats 0 in
/-- The original compact diamond fixes the same endpoint clock values at
all parameters. Padding only on the one actually timelike reference line
therefore gives the same two time bounds at every true sharp parameter. -/
theorem c30rTod5_one_retained_original_causal_window_gives_all_its_genuine_two_way_core_paths_in_the_same_closed_sharp_family
 (A:ActualSpatialMetricAtlas B)(F:C30RTod5ActualSameFillingSharpFamily A)
 (δ:ℝ)(Q:∀s:Icc δ (1:ℝ),C30RTod5PhysicalFutureAffineColumn A F s.val)
 {z₀:SpaceModel}{K:Set H.outside}(W:C30RTod5FixedOriginalCausalWindow H z₀ K)
 (t:M→ℝ)(X:M→B)(p₀:B)
 (tc:ContinuousOn t W.tube)(xc:ContinuousOn X W.tube)
 (td:∀x∈W.tube,MDifferentiableAt STModel RModel t x)
 (xd:∀x∈W.tube,MDifferentiableAt STModel CutModel X x)
 (hq:∀p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
 (read:∀s:Icc δ (1:ℝ),∀x∈W.tube,∀v:TVec x,FutureTimelike H.g H.timeDirection x v→∃p,
   let y:=A.chart p (X x)
   let G:=(F.nativeSharp s.val).metricAt 0 p
   let z:=actualFillingNativeADMRead p y
   let U:=actualAxisRepack.symm (actualStationaryRealTangent (mfderiv STModel RModel t x v),
     (mfderiv CutModel 𝓘(ℝ,SpaceModel) (A.chart p) (X x)) (mfderiv STModel CutModel X x v))
   let V:=actualAxisRepack.symm ((1:ℝ),(Q s).v p y)
   X x∈(A.chart p).source ∧ chartB G z U U<0 ∧ chartB G z U V<0)
 (zero:∀q∈K,t q.val=0)
 (ref₁:X (H.flow.eval W.a (H.selectedEnd.ι z₀))=p₀)
 (ref₂:X (H.flow.eval W.b (H.selectedEnd.ι z₀))=p₀)
 (wait:∀s:Icc δ (1:ℝ),
      let G:=(F.nativeSharp s.val).metricAt 0 p₀
      let y:=A.chart p₀ p₀
      let z:=actualFillingNativeADMRead p₀ y
      let v:=actualAxisRepack.symm ((1:ℝ),(0:SpaceModel))
      let w:=actualAxisRepack.symm ((1:ℝ),(Q s).v p₀ y)
      chartB G z v v<0 ∧ chartB G z v w<0):
 let a:=t (H.flow.eval W.a (H.selectedEnd.ι z₀))
 let b:=t (H.flow.eval W.b (H.selectedEnd.ι z₀))
 let D:=|a|+|b|
 ∀s:Icc δ (1:ℝ),∀x∈(fun p:H.outside=>X p.val) '' K,
  C30RTod5TrueSharpFilledTimelikeChain A F s.val (Q s) (-D,p₀) (0,x) ∧
  C30RTod5TrueSharpFilledTimelikeChain A F s.val (Q s) (0,x) (D,p₀):=by
 intro a b D s x hx
 obtain ⟨q,Qq,rfl⟩:=hx
 obtain ⟨Aq,Bq⟩:=W.paths q Qq
 have go:=c30rTod5_each_actual_original_diamond_curve_is_read_as_its_own_true_timed_piece_in_the_same_sharp_copy
   A F s.val (Q s) W.tube t X tc xc td xd hq (read s) Aq
 have back:=c30rTod5_each_actual_original_diamond_curve_is_read_as_its_own_true_timed_piece_in_the_same_sharp_copy
   A F s.val (Q s) W.tube t X tc xc td xd hq (read s) Bq
 rw [zero q Qq,ref₁] at go
 rw [zero q Qq,ref₂] at back
 have ea:-D≤a:=by dsimp only [D];linarith only [neg_abs_le a,abs_nonneg b]
 have eb:b≤D:=by dsimp only [D];linarith only [le_abs_self b,abs_nonneg a]
 exact ⟨(c30rTod5_a_true_far_reference_orbit_pays_all_its_own_positive_waiting_times p₀ (-D) a ea (wait s)).trans go,
   back.trans (c30rTod5_a_true_far_reference_orbit_pays_all_its_own_positive_waiting_times p₀ b D eb (wait s))⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_retained_original_causal_window_gives_all_its_genuine_two_way_core_paths_in_the_same_closed_sharp_family
