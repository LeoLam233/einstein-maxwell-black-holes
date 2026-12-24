import C30RTod5TheTrueRawRankFamilyCarriesBothTheOldTimeOneNormalAndTheOldPathConeR3
import C30RTod5TheActualSharpTimeOnePathPiecesAreTheSameIntrinsicOldADMPathsOnTheirTemporalEndpointR4

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryTransform Tod3.SwitchedFlux Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false

variable {B : Type*} [TopologicalSpace B] [T2Space B] [ChartedSpace SpaceModel B]
  [IsManifold CutModel ∞ B] [PreconnectedSpace B] [Nonempty B]


/-- The original physical path cone pairs negatively with the same
moving filled observer before a normalized graph or any nonlinear solve. -/
theorem c30rTod5_each_true_old_retained_future_velocity_keeps_both_signs_in_the_same_moving_actual_sharp_family
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (d s : ℝ) (S : s∈Icc d (1:ℝ))
    (C : ∀ v∈Icc d (1:ℝ),C30RTod5PhysicalFutureAffineColumn A F v)
    (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target)
    (W : ℝ→SpaceModel) (WC : ContinuousOn W (Icc d (1:ℝ)))
    (same : ∀ v (V : v∈Icc d (1:ℝ)),(C v V).v p y=W v)
    (one : W 1=c30rTod5ActualUnitTimeSpatialColumn (F.G 1 p y))
    (joint : ∀ i j,ContinuousOn (fun r=>F.G r p y i j) (Icc d (1:ℝ)))
    (Lor : ∀ r∈Icc d (1:ℝ),∀ p y,y∈(A.chart p).target→
      ∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (F.G r p y) a b=graphMinkowskiPair (J a) (J b))
    (rank : ∀ r∈Icc d (1:ℝ),∃ (a ell : ℝ),0<a∧ell∈Icc (0:ℝ) 1∧
      F.G r p y=horizontalSharpMetric (F.G 1 p y) stationTime ell a)
    (oldNorm : sharpNorm (F.G 1 p y) stationTime<1)
    (oldTime : ((F.G 1 p y)⁻¹) 0 0<0)
    (t : ℝ) (v : SpaceModel) (t₀ : 0<t)
    (oldPath : chartB ((F.nativeSharp 1).metricAt 0 p) (actualFillingNativeADMRead p y)
      (actualAxisRepack.symm (t,v)) (actualAxisRepack.symm (t,v))<0):
    let G:=(F.nativeSharp s).metricAt 0 p
    let z:=actualFillingNativeADMRead p y
    let x:=actualAxisRepack.symm (t,v)
    let W:=actualAxisRepack.symm ((1:ℝ),(C s S).v p y)
    chartB G z x x<0 ∧ chartB G z x W<0 := by
  let G (r : ℝ) := (F.nativeSharp r).metricAt 0 p
  let z := actualFillingNativeADMRead p y
  let x := actualAxisRepack.symm (t,v)
  let N (r : ℝ) := actualAxisRepack.symm ((1:ℝ),W r)
  let q (r : ℝ) := chartB (G r) z x (N r)
  have read (r : ℝ) : G r z=F.G r p y := F.nativeSharpReadsAllOriginalMetricSlots r 0 p y
  have Nc : ContinuousOn N (Icc d (1:ℝ)) :=
    actualAxisRepack.symm.continuous.comp_continuousOn (continuousOn_const.prodMk WC)
  have qC : ContinuousOn q (Icc d (1:ℝ)) := by
    simp only [q,chartB_eval,read]
    exact continuousOn_finset_sum _ (fun i _=>continuousOn_finset_sum _ (fun j _=>
      (joint i j).mul (continuousOn_const.mul ((axisRead j).continuous.comp_continuousOn Nc))))
  have cone (r : ℝ) (R : r∈Icc d (1:ℝ)) :=
    c30rTod5_the_same_old_clock_normal_keeps_its_actual_future_path_cone_in_the_true_rank_core
      A F d p y Y r R joint (fun a A=>Lor a A p y Y) rank oldNorm oldTime t v t₀ oldPath
  have no (r : ℝ) (R : r∈Icc d (1:ℝ)) : q r≠0 := by
    have xN : chartB (G r) z x x<0 := (cone r R).2.1
    have NN : chartB (G r) z (N r) (N r)<0 := by
      change chartB (G r) z (actualAxisRepack.symm (1,W r)) (actualAxisRepack.symm (1,W r))<0
      rw [←same r R]
      exact (C r R).actualTimelike p y Y
    obtain ⟨J,JJ⟩ := Lor r R p y Y
    have sy : (G r z).transpose=G r z := by rw [read]; exact F.symmetric r p y Y
    have ch (a b : SpaceTimeModel) : chartB (G r) z a b=graphMinkowskiPair (J a) (J b) := by
      rw [←c30rLead14_same_old_metric_pair_as_its_true_bilinear_operator (G r) z a b sy,read,JJ]
    rw [ch] at xN NN
    change chartB (G r) z x (N r)≠0
    rw [ch]
    exact c30rTod5_written_timelike_pair_does_not_vanish _ _ xN NN
  have O : (1:ℝ)∈Icc d 1 := ⟨S.1.trans S.2,le_rfl⟩
  have q1 : q 1<0 := by
    change chartB (G 1) z x (actualAxisRepack.symm (1,W 1))<0
    rw [one]
    exact (cone 1 O).2.2
  have qs : q s<0 := by
    by_contra! bad
    obtain ⟨r,R,eq⟩ := (convex_Icc d (1:ℝ)).isPreconnected.image q qC |>.Icc_subset
      (mem_image_of_mem q O) (mem_image_of_mem q S) ⟨q1.le,bad⟩
    exact no r R eq
  have pair : chartB (G s) z x (actualAxisRepack.symm (1,(C s S).v p y))<0 := by
    rw [same s S]; exact qs
  exact ⟨(cone s S).2.1,pair⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_each_true_old_retained_future_velocity_keeps_both_signs_in_the_same_moving_actual_sharp_family
