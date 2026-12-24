import C30RTod5OnePhysicalOldGraphAngleR6
import C30RTod5OriginalNormalOrientationR2
import C30RTod5JointPhysicalADMAtlas

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryTransform
open scoped Topology ContDiff Matrix BigOperators
noncomputable section

variable {B : Type*} [TopologicalSpace B] [CompactSpace B] [Nonempty B] [PreconnectedSpace B]

private theorem c30rTod5_exact_weighted_normal_angle_is_at_least_one_after_its_physical_sign
    (G : Cov2) (z n V : SpaceTimeModel) (S : (G z).transpose=G z)
    (J : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (F : ∀ a b,chartB G z a b=graphMinkowskiPair (J a) (J b))
    (nU : chartB G z n n= -1) (vU : chartB G z V V= -1)
    (P : 0< -chartB G z n V) :
    1≤ -chartB G z n V := by
  let g := chartB G z
  let a := -g n V
  let w := n-a • V
  have sym (u v : SpaceTimeModel) : g u v=g v u := by
    change chartB G z u v=chartB G z v u
    exact c30rLead14_written_symm_of_same_matrix G z u v
      (fun i j=>congrArg (fun H : Matrix Ix4 Ix4 ℝ=>H j i) S)
  have Wn : g V w=0 := by
    dsimp only [w]
    rw [map_sub,map_smul,smul_eq_mul,sym V n]
    change g n V-a*g V V=0
    rw [vU]
    dsimp only [a]
    ring
  have Wv : g w w=a^2-1 := by
    dsimp only [w]
    simp only [map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,smul_eq_mul,
      show g n n= -1 from nU,show g V V= -1 from vU,sym V n]
    change -1-a*g n V-(a*(g n V-a*(-1)))=a^2-1
    dsimp only [a]
    ring
  have V0 : J V≠0 := by
    intro E
    have Vz := J.injective (E.trans J.map_zero.symm)
    rw [Vz,map_zero] at vU
    norm_num at vU
  have Q := c30rLead14_minkowski_causal_perp_written (J V) (J w) V0
    (by rw [←F,vU]; norm_num) (by rw [←F]; exact Wn)
  rw [←F] at Q
  change 0≤g w w at Q
  rw [Wv] at Q
  change 1≤a
  have pa : 0<a := P
  by_contra! bad
  have b := mul_pos (sub_pos.mpr bad) (show 0<a+1 by positivity)
  nlinarith only [Q,b]

set_option maxHeartbeats 0 in
/-- The true unit graph normal is cooriented by the actual temporal
clock, even in an ergoregion. On the single closed connected filled
slice the sign comes from an actual height maximum, then persists
because a timelike unit observer cannot be perpendicular to the
same timelike unit graph normal. It is not inferred from a Killing
column being timelike, and it is registered simultaneously in
every native chart. -/
theorem c30rTod5_the_actual_compact_filled_height_has_one_future_physical_weighted_angle_on_its_whole_slice
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A) (s : ℝ)
    (u : B→ℝ) (uC : Continuous u)
    (U : ∀ p,ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target)
    (P : D.pressureAdmissible s u)
    (T : ∀ p y,y∈(A.chart p).target→((D.metricAt s p (actualFillingNativeADMRead p y))⁻¹) 0 0<0)
    (L : ∀ p y,y∈(A.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (D.metricAt s p (actualFillingNativeADMRead p y)) a b=graphMinkowskiPair (J a) (J b)) :
    let R := D.registerSameHeight s u U P
    let v := fun p=>R.writtenOldAngle p (A.chart p p)
    Continuous v ∧ (∀ p,1≤v p) ∧
      ∀ p y,y∈(A.chart p).target→
        v ((A.chart p).symm y)= -chartB (R.G p) (R.read p y)
          (stationaryGraphNormalCoord (R.G p) (R.slope p) (R.read p y))
          (graphActualTemporalObserver (R.G p) (axisRead 0) (R.read p y)) := by
  intro R v
  obtain ⟨vC,read⟩ := R.the_global_old_angle_is_continuous_and_reads_its_same_original_graph_in_every_chart T
  have S (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) :
      (R.G p (R.read p y)).transpose=R.G p (R.read p y) := by
    change (D.metricAt s p (actualFillingNativeADMRead p y)).transpose=
      D.metricAt s p (actualFillingNativeADMRead p y)
    rw [actualFilling_native_ADM_metric_reads_same_spatial_slot]
    unfold actualFillingADMShiftMatrix actualRankMetric
    rw [one_smul,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
      D.symmetric p y Y,Matrix.mul_assoc]
  have angleRead (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) :
      R.writtenOldAngle p y= -chartB (R.G p) (R.read p y)
        (stationaryGraphNormalCoord (R.G p) (R.slope p) (R.read p y))
        (graphActualTemporalObserver (R.G p) (axisRead 0) (R.read p y)) := by
    change actualFillingOldWrittenHeightAngle (R.G p) (R.slope p) (R.read p y)=_
    simpa only [add_zero] using c30rTod5_the_same_written_old_stationary_angle_is_the_actual_pairing_with_its_temporal_observer
      (R.G p) (R.slope p) (R.read p y) 0 (S p y Y) (isUnit_iff_ne_zero.mpr (R.negative p y Y).ne)
  have forms (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) :
      let G := R.G p
      let z := R.read p y
      let n := stationaryGraphNormalCoord G (R.slope p) z
      let V := graphActualTemporalObserver G (axisRead 0) z
      chartB G z n n= -1 ∧ chartB G z V V= -1 ∧
        ∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,∀ a b,chartB G z a b=graphMinkowskiPair (J a) (J b) := by
    intro G z n V
    have gu : IsUnit (G z).det := isUnit_iff_ne_zero.mpr (R.negative p y Y).ne
    have qp : 0<graphActualClockSquare G (axisRead 0) z := by
      rw [c30rLead14_written_time_axis_square_is_the_true_inverse_slot]
      exact neg_pos.mpr (T p y Y)
    obtain ⟨J,F⟩ := L p y Y
    exact ⟨actualGraph_written_same_physical_normal_is_unit G (R.slope p) z
      (S p y Y) gu (R.inverseSymmetric p y Y) (R.pressure p y Y),
      actualGraph_temporalObserver_unit G (axisRead 0) z gu qp,
      J,fun a b=>(c30rLead14_same_old_metric_pair_as_its_true_bilinear_operator G z a b
        (S p y Y)).symm.trans (F a b)⟩
  have nz (p : B) : v p≠0 := by
    let y := A.chart p p
    have Y : y∈(A.chart p).target := (A.chart p).map_source (A.memSource p)
    obtain ⟨nU,VU,J,F⟩ := forms p y Y
    let G := R.G p
    let z := R.read p y
    let n := stationaryGraphNormalCoord G (R.slope p) z
    let V := graphActualTemporalObserver G (axisRead 0) z
    have Jn : J n≠0 := by
      intro E
      have nn := J.injective (E.trans J.map_zero.symm)
      change chartB G z n n= -1 at nU
      rw [nn,map_zero] at nU
      norm_num at nU
    intro E
    have e : chartB G z n V=0 := by
      have q := (angleRead p y Y).symm.trans E
      exact neg_eq_zero.mp q
    have q := c30rLead14_minkowski_causal_perp_written (J n) (J V) Jn
      (by rw [←F]; exact nU.trans_le (by norm_num)) ((F n V).symm.trans e)
    rw [←F] at q
    exact (not_le_of_gt (by norm_num : (-1:ℝ)<0)) (VU ▸ q)
  obtain ⟨p,_,top⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty : (univ : Set B).Nonempty) uC.continuousOn
  have pv : 0<v p := by
    let y := A.chart p p
    let w := u∘(A.chart p).symm
    let G := R.G p
    let z := R.read p y
    let Q := (G z)⁻¹
    let θ := actualFillingADMTimeCovector
    have Y : y∈(A.chart p).target := (A.chart p).map_source (A.memSource p)
    have h : IsLocalMax w y := by
      apply Eventually.of_forall
      intro k
      change u ((A.chart p).symm k)≤u ((A.chart p).symm (A.chart p p))
      rw [(A.chart p).left_inv (A.memSource p)]
      exact top (mem_univ _)
    have d : fderiv ℝ w y=0 := h.fderiv_eq_zero
    have slope : R.slope p z=0 := by
      funext i
      change fderiv ℝ w (actualAxisRepack (actualFillingNativeADMRead p y)).2 (endUnitAxis i)=0
      rw [actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply,d,_root_.zero_apply]
    have con : actualFillingTimeGraphConormal (R.slope p z)=θ := by
      rw [slope]
      funext i
      refine Fin.cases ?_ (fun k=>?_) i
      · rfl
      · simp [θ,actualFillingTimeGraphConormal,actualFillingADMTimeCovector]
    have q : θ ⬝ᵥ (Q*ᵥθ)=Q 0 0 := by
      change (∑ i : Ix4,θ i*(∑ j : Ix4,Q i j*θ j))=_
      rw [Fin.sum_univ_succ]
      simp only [θ,actualFillingADMTimeCovector,Fin.cases_zero,Fin.cases_succ,one_mul,zero_mul,
        Finset.sum_const_zero,add_zero]
      rw [Fin.sum_univ_succ]
      simp [θ,actualFillingADMTimeCovector]
    have qt : Q 0 0<0 := T p y Y
    change 0<actualFillingOldWrittenHeightAngle G (R.slope p) z
    unfold actualFillingOldWrittenHeightAngle
    dsimp only
    rw [con,q]
    exact div_pos (mul_pos_of_neg_of_neg (neg_lt_zero.mpr
      (Real.rpow_pos_of_pos (neg_pos.mpr qt) _)) qt)
      (Real.sqrt_pos.mpr (R.pressure p y Y))
  have vp (q : B) : 0<v q := by
    by_contra! qn
    have h : 0∈Icc (v q) (v p) := ⟨qn,pv.le⟩
    obtain ⟨y,Y⟩ := (isPreconnected_range vC).Icc_subset (mem_range_self q) (mem_range_self p) h
    exact nz y Y
  refine ⟨vC,?_,fun p y Y=>(read p y Y).trans (angleRead p y Y)⟩
  intro p
  let y := A.chart p p
  have Y : y∈(A.chart p).target := (A.chart p).map_source (A.memSource p)
  obtain ⟨nU,VU,J,F⟩ := forms p y Y
  have E : v p= -chartB (R.G p) (R.read p y)
      (stationaryGraphNormalCoord (R.G p) (R.slope p) (R.read p y))
      (graphActualTemporalObserver (R.G p) (axisRead 0) (R.read p y)) := angleRead p y Y
  rw [E]
  exact c30rTod5_exact_weighted_normal_angle_is_at_least_one_after_its_physical_sign _ _ _ _
    (S p y Y) J F nU VU (E ▸ vp p)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_actual_compact_filled_height_has_one_future_physical_weighted_angle_on_its_whole_slice
