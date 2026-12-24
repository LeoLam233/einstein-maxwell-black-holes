import C30RSeatSpin.OriginalPhysicalTheSameRetainedSourceHasItsOwnTrueFutureAffineColumnThroughoutTheClosedSharpFamilyR4
import C30RTod5TheSameOldFuturePathRemainsStrictlyTimelikeWithTheMovingPhysicalObserverBeforeAnySharpGraphR2
import C30RTod5TheLiteralOriginalCanonicalMetricInItsOwnUnchangedStationaryRoomSuppliesTheActualOldNormAndWholeRankFamily
import C30RTod5TheOriginalUnchangedStationaryRimPullbackPaysItsExactSmoothMetricItsTrueComparisonPressureAndTheAffineRightTime
import C30RTod5TheTrueWrittenAffineClockMeasuresItsExactInverseTimeEntryAndEveryActualComparisonMargin
namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic Tod3.SpinClifford Tod3.SwitchedFlux Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

private theorem tod6_actual_comparison_clock_reads_positive_on_the_other_vector_of_its_own_same_future_sheet
    (G:Cov2)(z X W:SpaceTimeModel)(θ:SpaceTimeModel→ℝ)(S:(G z).transpose=G z)(D:IsUnit (G z).det)
    (L:SpaceTimeModel≃L[ℝ]SpaceTimeModel)(lor:∀a b,chartB G z a b=graphMinkowskiPair (L a) (L b))
    (x2:chartB G z X X<0)(w2:chartB G z W W<0)(xw:chartB G z X W<0)
    (positive:0<graphActualClockSquare G θ z)(sign:0<fderiv ℝ θ z X):
    0<fderiv ℝ θ z W:=by
  let U:=graphActualTemporalObserver G θ z
  let a:ℝ:=(graphActualClockSquare G θ z)^(-(1/2):ℝ)
  have ap:0<a:=Real.rpow_pos_of_pos positive _
  have un:chartB G z U U= -1:=actualGraph_temporalObserver_unit G θ z D positive
  have pair(v:SpaceTimeModel):chartB G z v U= -a*fderiv ℝ θ z v:=
    c30rLead14_actual_clock_observer_pairs_with_the_original_clock G θ z v D
  have xu:chartB G z X U<0:=(pair X).trans_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos ap) sign)
  have sym(v w:SpaceTimeModel):chartB G z v w=chartB G z w v:=
    c30rLead14_written_symm_of_same_matrix G z v w (fun i j=>(congrArg (fun m:Matrix Ix4 Ix4 ℝ=>m i j) S).symm)
  have wu:chartB G z W U<0:=by
    rw [lor]
    apply c30rTod5_written_genuine_same_future_pair_has_negative_contraction (L W) (L U) (L X)
    · exact (lor W W).symm.trans_lt w2
    · exact (lor U U).symm.trans_lt (un.trans_lt (by norm_num))
    · exact (lor X X).symm.trans_lt x2
    · exact (lor W X).symm.trans_lt ((sym W X).trans_lt xw)
    · exact (lor U X).symm.trans_lt ((sym U X).trans_lt xu)
  rw [pair,neg_mul,neg_lt_zero] at wu
  exact pos_of_mul_pos_right wu ap.le

/-- A reference graph selected on the original core (possibly on a completely
different compact double) orients the current filling's future column as soon
as its own conormal has positive pressure and reads the actual original future
direction positively in that same original coordinate. The metric rank
formula, true old time inequality, common future cone, and time orientation
of the padded function elsewhere are not additional hypotheses. -/
theorem c30rTod6_every_true_unchanged_filling_column_reads_the_correct_sign_of_the_independently_selected_late_physical_clock_from_the_actual_original_future_direction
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
        ∀a b,actualFillingPair4 (F.G r p y) a b=graphMinkowskiPair (J a) (J b)):
    let z:=actualFillingNativeADMRead k y
    c30rInsideSource H p z →
    (∀r∈Icc d (1:ℝ),F.G r k y=c30rGSharpFromOriginal N Q p r z) →
    ∀ θ:SpaceTimeModel→ℝ,0<graphActualClockSquare (c30rGSharpFromOriginal N Q p s) θ z →
    (∀v:SpaceTimeModel,∀a:ℝ,0<a→
      mfderiv STModel STModel (c30rSourceRoom N p) z v=a • H.timeDirection (c30rSourceRoom N p z) →
      0<fderiv ℝ θ z v) →
    0<fderiv ℝ θ z (actualAxisRepack.symm ((1:ℝ),(C s S).v k y)):=by
  intro z inside agree θ price signedClock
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
  have val(r:ℝ):G r z=F.G r k y:=F.nativeSharpReadsAllOriginalMetricSlots r 0 k y
  have pair(r:ℝ)(hr:r∈Icc d 1)(a b:SpaceTimeModel):
      chartB (G r) z a b=chartB (c30rGSharpFromOriginal N Q p r) z a b:=by
    simp only [chartB_eval,val,agree r hr]
  have oldTime:((F.G 1 k y)⁻¹) 0 0<0:=by
    have F0: T ∘ c30rSourceRoom N p = axisRead 0 :=
      funext (c30rTod5_the_same_matched_original_product_reads_its_own_true_affine_time_in_each_unchanged_four_dimensional_room N T readT p)
    have b:=((c30rTod5_the_unchanged_actual_rim_room_supplies_its_real_smooth_metric_and_strict_clock_pressure_on_its_whole_original_open_buffer
      N Q p H.outside H.actualOutside_isOpen T smooth future).2.2.2.1 z ⟨inside,ow⟩).2.2
    rw [F0,c30rTod5_the_actual_affine_time_covector_has_exactly_the_negative_inverse_time_slot_of_its_written_physical_metric] at b
    rw [agree 1 o];exact neg_pos.mp b
  let V:=actualAxisRepack.symm ((1:ℝ),v)
  let W':=actualAxisRepack.symm ((1:ℝ),(C s S).v k y)
  have oldV:chartB (G 1) z V V<0:=(pair 1 o V V).trans_lt (tim 1 ⟨zero_le_one,le_rfl⟩)
  obtain ⟨vNeg,mixed⟩:=c30rTod5_each_true_old_retained_future_velocity_keeps_both_signs_in_the_same_moving_actual_sharp_family
    A F d s S C k y Y W wc wread one joint Lor old.2 old.1 oldTime 1 v zero_lt_one oldV
  have wNeg:chartB (G s) z W' W'<0:=(C s S).actualTimelike k y Y
  have det:IsUnit ((G s z).det):=by
    apply isUnit_iff_ne_zero.mpr
    rw [val]
    exact (F.negative s k y Y).ne
  have sym:(G s z).transpose=G s z:=by rw [val];exact F.symmetric s k y Y
  obtain ⟨L,read⟩:=Lor s S k y Y
  have ret(a b:SpaceTimeModel):chartB (G s) z a b=graphMinkowskiPair (L a) (L b):=by
    rw [←c30rLead14_same_old_metric_pair_as_its_true_bilinear_operator (G s) z a b sym,val,read]
  have actual:0<graphActualClockSquare (G s) θ z:=by
    unfold graphActualClockSquare graphActualClockGradient at price ⊢
    rw [val,agree s S]; exact price
  exact tod6_actual_comparison_clock_reads_positive_on_the_other_vector_of_its_own_same_future_sheet
    (G s) z V W' θ sym det L ret vNeg wNeg mixed actual (signedClock V b bp physical)
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_every_true_unchanged_filling_column_reads_the_correct_sign_of_the_independently_selected_late_physical_clock_from_the_actual_original_future_direction
