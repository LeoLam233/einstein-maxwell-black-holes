import C30RSeatSpin.OriginalPhysicalTheTrueCoreAngleUsesTheFiniteReceivingRoomsThatActuallyPayItsFixedClockReserve
import C30RTod5TheTrueRawRankFamilyCarriesBothTheOldTimeOneNormalAndTheOldPathConeR3

/-! In a true retained comparison room the old future path vector
keeps its sign not only with the old comparison column but with
the continuous, *moving* actual filled observer. This gives the
signed clock differential of the same positive graph needed to
pick the one late reference for the true core. -/

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryTransform Tod3.SwitchedFlux Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false

variable {B : Type*} [TopologicalSpace B] [T2Space B] [ChartedSpace SpaceModel B]
  [IsManifold CutModel ∞ B] [PreconnectedSpace B] [Nonempty B]

/-- A path vector with positive old time component and negative
old square has negative pairing with the genuine moving future
observer of the same installed family. The graph clock sign is
then produced by the existing physical positivity of its solution. -/
theorem c30rTod2_the_old_true_timelike_path_vector_keeps_negative_pairing_with_the_same_continuous_moving_filling_column_and_orients_the_actual_late_graph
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
      (actualAxisRepack.symm (t,v)) (actualAxisRepack.symm (t,v))<0)
    (u : B→ℝ) (UC : ∀ k,ContDiffOn ℝ 2 (u∘(A.chart k).symm) (A.chart k).target)
    (P : (F.nativeSharp s).pressureAdmissible 0 u)
    (initial : ∃ k : B,
      let q := A.chart k k
      let G := (F.nativeSharp s).metricAt 0 k
      let z := actualFillingNativeADMRead k q
      let U := actualAxisRepack.symm ((1:ℝ),(C s S).v k q)
      chartB G z (eAxis 0) (eAxis 0)<0 ∧ chartB G z U (eAxis 0)<0) :
    0<t-fderiv ℝ (u∘(A.chart p).symm) y v ∧
      ∀ a c : ℝ,0<fderiv ℝ (c30rTod5TrueComparisonClock (u∘(A.chart p).symm) c)
        (actualAxisRepack.symm (a,y)) (actualAxisRepack.symm (t,v)) := by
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
  have D := c30rTod5_one_actual_future_physical_column_orients_every_true_sharp_path_from_the_same_positive_graph
    A F s (C s S) u UC P (Lor s S) initial p y Y t v (cone s S).2.1 pair
  refine ⟨D,?_⟩
  intro a c
  let π : SpaceTimeModel→L[ℝ]SpaceModel :=
    (ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp actualAxisRepack.toContinuousLinearMap
  let b := actualAxisRepack.symm (a,y)
  let h := u∘(A.chart p).symm
  have yb : π b=y := by
    change (actualAxisRepack (actualAxisRepack.symm (a,y))).2=y
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have xv : π x=v := by
    change (actualAxisRepack (actualAxisRepack.symm (t,v))).2=v
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have hf : DifferentiableAt ℝ h (π b) := by
    rw [yb]
    exact ((UC p).contDiffAt ((A.chart p).open_target.mem_nhds Y)).differentiableAt (by norm_num)
  have dθ := (((axisRead 0).hasFDerivAt.sub (hf.hasFDerivAt.comp b π.hasFDerivAt)).add_const c)
  change HasFDerivAt (c30rTod5TrueComparisonClock h c) _ b at dθ
  change 0<fderiv ℝ (c30rTod5TrueComparisonClock h c) b x
  rw [dθ.fderiv]
  change 0<axisRead 0 x-(fderiv ℝ h (π b)) (π x)
  rw [yb,xv]
  exact D

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_the_old_true_timelike_path_vector_keeps_negative_pairing_with_the_same_continuous_moving_filling_column_and_orients_the_actual_late_graph
