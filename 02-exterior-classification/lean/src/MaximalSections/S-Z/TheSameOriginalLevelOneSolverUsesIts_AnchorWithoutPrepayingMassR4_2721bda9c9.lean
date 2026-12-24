import C30RTod5TheOriginalCarriedAndJoinedTemporalNormalsMakeOneSmoothPhysicalFutureColumnR3
import C30RTod5TheSameActualCausalTubePaysBothGenuineRetainedPhysicalCopiesR5

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {B:Type*}[TopologicalSpace B][T2Space B][ChartedSpace SpaceModel B][IsManifold CutModel ∞ B]

/-- On the original level one, the exact solver's spatial time-one
observer is the actual normalized temporal gradient throughout the
filled atlas. Its one marked timelike stationary orbit gives the
common sign anchor. This construction precedes the positive-mass
step and introduces no new Lorentz family or lapse condition. -/
theorem c30rTod5_the_actual_level_one_solver_has_the_smooth_native_future_column_from_its_true_affine_temporal_metric_and_same_marked_outer_anchor
    (A:ActualSpatialMetricAtlas B)(F:C30RTod5ActualSameFillingSharpFamily A)
    (temporal:∀p y,y∈(A.chart p).target→((F.G 1 p y)⁻¹) 0 0<0)
    (fixed:B)(timelike:F.G 1 fixed (A.chart fixed fixed) 0 0<0):
    ∃C:C30RTod5PhysicalFutureAffineColumn A F 1,
      (∀p y,C.v p y=c30rTod5ActualUnitTimeSpatialColumn (F.G 1 p y)) ∧
      let y:=A.chart fixed fixed
      let G:=(F.nativeSharp 1).metricAt 0 fixed
      let z:=actualFillingNativeADMRead fixed y
      let W:=actualAxisRepack.symm ((1:ℝ),C.v fixed y)
      chartB G z (eAxis 0) (eAxis 0)<0 ∧ chartB G z W (eAxis 0)<0 := by
  obtain ⟨C,cv⟩:=c30rTod5_the_actual_old_normal_and_same_joined_temporal_normal_give_one_global_physical_time_column
    A F 1 (univ:Set B) isOpen_univ (fun _=>1) continuous_const
    (fun _=>⟨zero_le_one,le_rfl⟩) (fun q h=>False.elim (h (mem_univ q)))
    temporal (fun p y h _=>temporal p y h) (fun p y h bad=>False.elim (lt_irrefl (1:ℝ) bad))
  have v(p:B)(y:SpaceModel):C.v p y=c30rTod5ActualUnitTimeSpatialColumn (F.G 1 p y):=by
    rw [cv,sub_self,zero_smul,one_smul,zero_add]
  refine ⟨C,v,?_⟩
  intro y G z W
  have yt:y∈(A.chart fixed).target:=(A.chart fixed).map_source (A.memSource fixed)
  have exactG:G z=F.G 1 fixed y:=F.nativeSharpReadsAllOriginalMetricSlots 1 0 fixed y
  have sy:(G z).transpose=G z:=exactG.symm ▸ F.symmetric 1 fixed y yt
  have dt:((G z)⁻¹) 0 0<0:=by rw [exactG];exact temporal fixed y yt
  have nondeg:IsUnit (G z).det:=by rw [exactG];exact isUnit_iff_ne_zero.mpr (F.negative 1 fixed y yt).ne
  constructor
  · have basis:chartB G z (eAxis 0) (eAxis 0)=G z 0 0:=by
      rw [chartB_eval]
      simp [eAxis,PiLp.toLp_apply]
    rw [basis,exactG]
    exact timelike
  · have eqW:W=actualAxisRepack.symm ((1:ℝ),c30rTod5ActualUnitTimeSpatialColumn (G z)):=by
      dsimp only [W]
      rw [v,exactG]
    have s i j:G z i j=G z j i:=by
      have h:=congrArg (fun M:Matrix Ix4 Ix4 ℝ=>M j i) sy
      exact h
    have swap:chartB G z W (eAxis 0)=chartB G z (eAxis 0) W:=by
      rw [chartB_eval,chartB_eval,Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [s j i]
      ring
    rw [swap,eqW,c30rTod5_actual_unit_time_column_pairs_as_the_original_clock_not_as_the_Killing_vector G z nondeg dt.ne]
    simp only [eAxis,PiLp.toLp_apply,if_true]
    exact one_div_neg.mpr dt

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

/-- The sign anchor is the original physical stationary event, not
a separate timelikeness assumption on a newly installed chart. -/
theorem c30rTod5_the_same_original_marked_causal_anchor_and_temporal_rows_pay_the_actual_future_observer_of_the_already_chosen_old_solver
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (A:ActualSpatialMetricAtlas B)(F:C30RTod5ActualSameFillingSharpFamily A)
    (fixed:B)(q:C30RBase H)
    (calm:let x:=(N.product (0,q)).val;H.g x (H.T x) (H.T x)<0)
    (temporal:∀p y,y∈(A.chart p).target→((F.G 1 p y)⁻¹) 0 0<0):
    letI:=H.actualOrbitChartedSpace
    (F.G 1 fixed (A.chart fixed fixed)=
      c30rGSharpFromOriginal N Qe q 1 (actualAxisRepack.symm (0,(extChartAt CutModel q) q)))→
    ∃ C:C30RTod5PhysicalFutureAffineColumn A F 1,
      let y:=A.chart fixed fixed
      let G:=(F.nativeSharp 1).metricAt 0 fixed
      let z:=actualFillingNativeADMRead fixed y
      let W:=actualAxisRepack.symm ((1:ℝ),C.v fixed y)
      chartB G z (eAxis 0) (eAxis 0)<0 ∧ chartB G z W (eAxis 0)<0 := by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro raw
  let z:=actualAxisRepack.symm ((0:ℝ),extChartAt CutModel q q)
  have v:c30rInsideSource H q z:=by
    change (actualAxisRepack z).2∈(extChartAt CutModel q).target
    simp only [z,ContinuousLinearEquiv.apply_symm_apply]
    exact (extChartAt CutModel q).map_source (mem_extChartAt_source q)
  have G:=c30rEveryChartReadsSameSharpGlobalTensor N Qe q 1 z v 0 0
  change c30rGSharpFromOriginal N Qe q 1 z 0 0=
    c30rGlobalSharpTensor Qe 1 (c30rSourceRoom N q z)
      (mfderiv STModel STModel (c30rSourceRoom N q) z (eAxis 0))
      (mfderiv STModel STModel (c30rSourceRoom N q) z (eAxis 0)) at G
  rw [c30rSharpIdentityAtOriginalParameter,c30rSourceClockIsOriginal N q z v] at G
  have pt:c30rSourceRoom N q z=(N.product (0,q)).val:=by
    change (N.product ((actualAxisRepack z).1,(extChartAt CutModel q).symm (actualAxisRepack z).2)).val=_
    rw [show actualAxisRepack z=(0,extChartAt CutModel q q) from actualAxisRepack.apply_symm_apply _,
      (extChartAt CutModel q).left_inv (mem_extChartAt_source q)]
  have trueT:F.G 1 fixed (A.chart fixed fixed) 0 0<0:=by
    rw [raw,G,pt]
    exact calm
  obtain ⟨C,_,h⟩:=c30rTod5_the_actual_level_one_solver_has_the_smooth_native_future_column_from_its_true_affine_temporal_metric_and_same_marked_outer_anchor
    A F temporal fixed trueT
  exact ⟨C,h⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_level_one_solver_has_the_smooth_native_future_column_from_its_true_affine_temporal_metric_and_same_marked_outer_anchor

#print axioms EMClassification.Tod4.c30rTod5_the_same_original_marked_causal_anchor_and_temporal_rows_pay_the_actual_future_observer_of_the_already_chosen_old_solver
