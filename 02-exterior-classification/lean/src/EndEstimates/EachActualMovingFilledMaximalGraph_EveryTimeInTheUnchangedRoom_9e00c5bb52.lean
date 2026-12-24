import C30RTod6EveryTrueRetainedPositiveBandOrientsThePaddedLateGraphClockFromOnlyItsActualOriginalTimelikeDirectionAcrossDifferentFilledManifolds
import C30RSeatSpin.OriginalPhysicalTheSameMovingFilledFutureColumnKeepsTheOriginalFutureGraphClockThroughoutTheActualPositiveBandR2
namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic Tod3.SpinClifford Tod3.SwitchedFlux Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

/-- The actual solved maximal graph pays its own old-future clock sign,
at every original stationary time (not merely at zero). There is no
coorientation assumption on separately chosen spatial reference heights.
The scale b/a relates the two actual preimages of the same timelike
physical vector in the same genuine inverse writer. -/
theorem c30rTod6_a_genuine_solved_positive_root_in_its_own_filled_metric_reads_every_true_original_future_direction_positively_at_every_time_on_the_retained_chart
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (T:M→ℝ)(smooth:ContMDiffOn STModel RModel ∞ T H.outside)
    (readT:∀q:H.actualOutsideOpen,N.product.symm q=(T q.val,H.actualOrbitProjection q))
    (future:∀q∈H.outside,∀v:TVec q,FutureCausal H.g H.timeDirection q v→
      0<actualStationaryRealTangent (mfderiv STModel RModel T q v))
    (gap:∀x∈H.outside,c30rOriginalF H x<1)
    {B:Type*}[TopologicalSpace B][T2Space B][ChartedSpace SpaceModel B][IsManifold CutModel ∞ B]
    [PreconnectedSpace B][Nonempty B](A:ActualSpatialMetricAtlas B)(F:C30RTod5ActualSameFillingSharpFamily A)
    (d s:ℝ)(dp:0≤d)(S:s∈Icc d (1:ℝ))(C:∀r∈Icc d (1:ℝ),C30RTod5PhysicalFutureAffineColumn A F r)
    (p:C30RBase H)(k:B)(y:SpaceModel)(Y:y∈(A.chart k).target)
    (W:ℝ→SpaceModel)(wc:ContinuousOn W (Icc d (1:ℝ)))(wread:∀r (R:r∈Icc d (1:ℝ)),(C r R).v k y=W r)
    (one:W 1=c30rTod5ActualUnitTimeSpatialColumn (F.G 1 k y))
    (joint:∀i j,ContinuousOn (fun r=>F.G r k y i j) (Icc d (1:ℝ)))
    (Lor:∀r∈Icc d (1:ℝ),∀p y,y∈(A.chart p).target→∃J:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀a b,actualFillingPair4 (F.G r p y) a b=graphMinkowskiPair (J a) (J b))
    (u:B→ℝ)(uc:∀j,ContDiffOn ℝ 2 (u∘(A.chart j).symm) (A.chart j).target)
    (pos:(F.nativeSharp s).pressureAdmissible 0 u)
    (initial:∃ l:B,let x:=A.chart l l;let M₀:=(F.nativeSharp s).metricAt 0 l
      let z₀:=actualFillingNativeADMRead l x;let W₀:=actualAxisRepack.symm ((1:ℝ),(C s S).v l x)
      chartB M₀ z₀ (eAxis 0) (eAxis 0)<0 ∧ chartB M₀ z₀ W₀ (eAxis 0)<0)
    (t:ℝ):
    let z:=actualAxisRepack.symm (t,y)
    c30rInsideSource H p z→(∀r∈Icc d (1:ℝ),F.G r k y=c30rGSharpFromOriginal N Q p r z)→
      ∀c:ℝ,∀X:SpaceTimeModel,∀a:ℝ,0<a→
        mfderiv STModel STModel (c30rSourceRoom N p) z X=a • H.timeDirection (c30rSourceRoom N p z)→
        0<fderiv ℝ (c30rTod5TrueComparisonClock (u∘(A.chart k).symm) c) z X:=by
  intro z inside agree
  letI:=H.actualOrbitChartedSpace
  let m:H.actualOutsideOpen:=N.product ((actualAxisRepack z).1,(extChartAt CutModel p).symm (actualAxisRepack z).2)
  have ow:c30rSourceRoom N p z∈H.outside:=m.property
  have o:(1:ℝ)∈Icc d 1:=⟨S.1.trans S.2,le_rfl⟩
  have old:=c30rTod5_the_actual_original_retained_stationary_metric_pays_its_strict_old_Killing_norm_and_same_closed_positive_rank_deformation
    N Q p z inside gap (fun r=>F.G r k y) d dp o.1 agree
  have ts(a:ℝ)(q:C30RBase H):T (N.product (a,q)).val=a:=by
    have E:=congrArg Prod.fst (readT (N.product (a,q)))
    rw [N.product.symm_apply_apply] at E
    exact E.symm
  obtain ⟨v,b,bp,physical,tim⟩:=c30rTod2_each_retained_original_stationary_room_has_its_true_future_affine_column_from_the_matched_clock_for_the_entire_closed_sharp_family
    N Q T smooth ts (fun q u h=>future q.val q.property u h) p z inside (gap _ ow)
  let G(r:ℝ):=(F.nativeSharp r).metricAt 0 k
  let z₀:=actualFillingNativeADMRead k y
  have val(r:ℝ):G r z₀=F.G r k y:=F.nativeSharpReadsAllOriginalMetricSlots r 0 k y
  let V:=actualAxisRepack.symm ((1:ℝ),v)
  have oldV:chartB (G 1) z₀ V V<0:=by
    have E:chartB (G 1) z₀ V V=chartB (c30rGSharpFromOriginal N Q p 1) z V V:=by
      simp only [chartB_eval,val,agree 1 o]
    exact E.trans_lt (tim 1 ⟨zero_le_one,le_rfl⟩)
  have oldTime:((F.G 1 k y)⁻¹) 0 0<0:=by
    have F0: T ∘ c30rSourceRoom N p = axisRead 0 :=
      funext (c30rTod5_the_same_matched_original_product_reads_its_own_true_affine_time_in_each_unchanged_four_dimensional_room N T readT p)
    have b:=((c30rTod5_the_unchanged_actual_rim_room_supplies_its_real_smooth_metric_and_strict_clock_pressure_on_its_whole_original_open_buffer
      N Q p H.outside H.actualOutside_isOpen T smooth future).2.2.2.1 z ⟨inside,ow⟩).2.2
    rw [F0,c30rTod5_the_actual_affine_time_covector_has_exactly_the_negative_inverse_time_slot_of_its_written_physical_metric] at b
    rw [agree 1 o];exact neg_pos.mp b
  have hclock:=c30rTod2_the_old_true_timelike_path_vector_keeps_negative_pairing_with_the_same_continuous_moving_filling_column_and_orients_the_actual_late_graph
    A F d s S C k y Y W wc wread one joint Lor old.2 old.1 oldTime 1 v zero_lt_one oldV u uc pos initial
  obtain ⟨J,df⟩:=c30rTod5_actual_untouched_stationary_room_pays_its_own_all_four_tangent_columns_without_any_graph N p z inside
  have eval(X:SpaceTimeModel):J X=mfderiv STModel STModel (c30rSourceRoom N p) z X:=
    congrArg (fun L:SpaceTimeModel→L[ℝ]TVec (c30rSourceRoom N p z)=>L X) df
  intro c X a ap read
  have e:X=(a/b) • V:=by
    apply J.injective
    rw [map_smul,eval X,read,eval V,physical,smul_smul]
    rw [div_mul_cancel₀ a bp.ne']
  rw [e,map_smul,smul_eq_mul]
  exact mul_pos (div_pos ap bp) (hclock.2 t c)
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_a_genuine_solved_positive_root_in_its_own_filled_metric_reads_every_true_original_future_direction_positively_at_every_time_on_the_retained_chart
