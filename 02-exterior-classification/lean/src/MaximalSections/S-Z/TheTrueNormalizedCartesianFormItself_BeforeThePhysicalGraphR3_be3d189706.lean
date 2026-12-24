import C30RTod5TheActualHarmonicLogMetricKeepsEveryTrueFirstAndSecondWordWithOneUniformBufferBudget
import C30RTod5OneActualCompactLogRatioRoomGivesEveryNearbyOriginalHarmonicMetricAUniformStrictClockAndWeightReserveR4
import C30RTod5OneLiteralHarmonicLogComparisonRectangleAndItsWholePhysicalGraphStayInsideTheSameCartesianReceivingBuffer
import C30RTod5TheTrueCanonicalCartesianSpatialBlockSuppliesTheActualLorentzFrameUnderExactlyItsUniformFlatToleranceR4
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Mat" => (Matrix Ix4 Ix4 ℝ)

set_option maxHeartbeats 0 in
/-- A genuinely normalized harmonic Cartesian field pays the original
logarithmic three-wall clock, the true Lorentz coframe, and all required
weighted jets on the fixed physical comparison box. The input is exactly
the Cartesian coefficient and two spatial derivative prices; no graph,
no added temporal direction, and no data outside the true buffer. -/
theorem c30rTod5_the_true_normalized_cartesian_buffer_pays_its_genuine_logarithmic_wall_complete_lorentz_frame_and_joint_weighted_price
    : let K:=c30rTod5ClosedRectangularPhysicalComparisonBox 2 18 18
      let W:=c30rTod5HarmonicComparisonOpenSpacetimeBox
      let φ:=c30rTod5TrueRectangularLogWallClock (1/4) (1/4) ((1:ℝ)+1)
      let O:=ball (0:V) 64
      ∃ ε>0,∃ a b C L:ℝ,0≤a ∧ 0≤b ∧ 0≤C ∧ 0<L ∧
        ∀ B:V→Mat,
        (∀i j,ContDiffOn ℝ ∞ (fun y=>B y i j) O) →
        (∀y∈O,(B y).transpose=B y) →
        (∀y∈O,∀i j, |B y i j-originalRestFlatMetric i j|≤ε) →
        (∀y∈O,∀i j,let f:=fun x:V=>B x i j
          (∀k:Ix3,|graphDir (endUnitAxis k) f y|≤1) ∧
          ∀k l:Ix3,|graphDir (endUnitAxis l) (graphDir (endUnitAxis k) f) y|≤1) →
        let G:=c30rTod5HarmonicLogWrittenMetric B
        (∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) W) ∧
        (∀z∈W,(G z).transpose=G z ∧
          ∃ J:E≃L[ℝ]E,∀u v,chartB G z u v=graphMinkowskiPair (J u) (J v)) ∧
        ∀z∈K,(G z).det<0 ∧ (1/2:ℝ)≤ -G z 0 0 ∧ C30RLead14OriginalWeightedReserve G φ z a b C L := by
  intro K W φ O
  have h0:=c30rTod5_the_true_old_harmonic_log_box_sits_inside_the_actual_cartesian_buffer_and_receives_its_same_small_height_graph
    (fun _:V=>(0:ℝ)) (fun _ _=>by norm_num)
  dsimp only at h0
  have Kc:IsCompact K:=h0.1
  have kr:∀z∈K,0<axisRead 1 z:=h0.2.1
  have Oo:IsOpen O:=isOpen_ball
  have into:MapsTo c30rTod5HarmonicLogSpatialReceiver K O:=h0.2.2.1
  have inc:W⊆K:=h0.2.2.2.2.2.1
  obtain ⟨M,M1,jets⟩:=
    c30rTod5_the_true_harmonic_log_Gram_transports_all_native_first_and_second_cartesian_slot_budgets_on_one_fixed_buffer K Kc kr
  obtain ⟨H,H1,fac⟩:=
    c30rTod5_one_fixed_compact_positive_ratio_buffer_bounds_each_true_log_Gram_factor_and_all_its_first_and_second_coordinate_derivatives K Kc kr
  obtain ⟨η,ηp,a,b,C,L,a0,b0,c0,L0,reserve⟩:=
    c30rTod5_the_same_fixed_harmonic_log_wall_clock_has_a_uniform_open_pressure_and_weighted_reserve_for_the_actual_far_metric
      1 zero_le_one K Kc kr
  have Hp:0<H:=zero_lt_one.trans_le H1
  have H0:0≤H:=Hp.le
  let ε:=min (1/18:ℝ) (η/H)
  have εp:0<ε:=lt_min (by norm_num) (div_pos ηp Hp)
  have ε1:ε≤1/18:=min_le_left _ _
  let Q:=M*2
  have Q0:0≤Q:=mul_nonneg (zero_le_one.trans M1) (by norm_num)
  refine ⟨ε,εp,max a Q,b,C,L,le_max_of_le_left a0,b0,c0,L0,?_⟩
  intro B Bs sy close derivatives G
  have flat1(i j:Ix4):|originalRestFlatMetric i j|≤1:=by
    fin_cases i <;> fin_cases j <;> norm_num [originalRestFlatMetric,Matrix.diagonal_apply]
  have raw(z:E)(Z:z∈K)(i j:Ix4):
      let y:=c30rTod5HarmonicLogSpatialReceiver z
      let f:=fun x:V=>B x i j
      |f y|≤2 ∧ (∀k:Ix3,|graphDir (endUnitAxis k) f y|≤2) ∧
        ∀k l:Ix3,|graphDir (endUnitAxis l) (graphDir (endUnitAxis k) f) y|≤2 := by
    intro y f
    have Y:y∈O:=into Z
    have d:=derivatives y Y i j
    have e:=close y Y i j
    have f0:|f y|≤2:=calc
      _=|(B y i j-originalRestFlatMetric i j)+originalRestFlatMetric i j|:=by
        change |B y i j|=_
        rw [sub_add_cancel]
      _≤|B y i j-originalRestFlatMetric i j|+|originalRestFlatMetric i j|:=abs_add_le _ _
      _≤ε+1:=add_le_add e (flat1 i j)
      _≤2:=by linarith only [ε1]
    exact ⟨f0,fun k=>(d.1 k).trans (by norm_num),fun k l=>(d.2 k l).trans (by norm_num)⟩
  have actual:=jets B O Oo 2 (by norm_num) Bs into raw
  have flat(z:E):c30rTod5HarmonicLogWrittenMetric (fun _=>originalRestFlatMetric) z=c30rTod5FlatHarmonicLogRatioMetric z:=by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [c30rTod5HarmonicLogWrittenMetric,c30rTod5HarmonicLogWrittenEntryFactor,c30rTod5HarmonicLogAxisFactor,
        c30rTod5FlatHarmonicLogRatioMetric,originalRestFlatMetric,Matrix.diagonal_apply] <;> ring
  have near(z:E)(Z:z∈K)(i j:Ix4):|G z i j-c30rTod5FlatHarmonicLogRatioMetric z i j|≤η:=by
    rw [←flat z]
    let a:=c30rTod5HarmonicLogWrittenEntryFactor i j z
    let y:=c30rTod5HarmonicLogSpatialReceiver z
    change |a*B y i j-a*originalRestFlatMetric i j|≤η
    rw [←mul_sub,abs_mul]
    calc
      _≤H*ε:=mul_le_mul (fac z Z i j).1 (close y (into Z) i j) (abs_nonneg _) H0
      _≤H*(η/H):=mul_le_mul_of_nonneg_left (min_le_right _ _) H0
      _=η:=by field_simp [Hp.ne']
  have R:=reserve G Q Q0 near (fun z Z i v j=>(actual z Z i j).2.1 v)
    (fun z Z i w v j=>(actual z Z i j).2.2 v w)
  have gS(i j:Ix4):ContDiffOn ℝ ∞ (fun z=>G z i j) W:=by
    have s1:W⊆{z:E|0<axisRead 1 z}:=fun z Z=>kr z (inc Z)
    have ζs:ContDiffOn ℝ ∞ c30rTod5HarmonicLogSpatialReceiver {z:E|0<axisRead 1 z}:=
      (c30rTod5_the_true_harmonic_log_receiver_has_the_original_three_Cartesian_legs_and_keeps_the_exact_four_dimensional_shape
        (eAxis 1) (by simp [axisRead,eAxis])).2.1
    exact ((c30rTod5_the_actual_harmonic_log_column_factors_and_their_metric_entry_products_are_smooth_at_all_positive_ratios.2 i j).mono s1).mul
      ((Bs i j).comp (ζs.mono s1) (fun z Z=>into (inc Z)))
  have sym(z:E)(Z:z∈K):(G z).transpose=G z:=by
    ext i j
    change c30rTod5HarmonicLogWrittenEntryFactor j i z*B _ j i=
      c30rTod5HarmonicLogWrittenEntryFactor i j z*B _ i j
    rw [show B (c30rTod5HarmonicLogSpatialReceiver z) j i=B (c30rTod5HarmonicLogSpatialReceiver z) i j from
      congrArg (fun D:Mat=>D i j) (sy _ (into Z))]
    unfold c30rTod5HarmonicLogWrittenEntryFactor
    ring
  have Lor(z:E)(Z:z∈K):∃ J:E≃L[ℝ]E,∀u v,chartB G z u v=graphMinkowskiPair (J u) (J v):=by
    let D:=c30rTod5HarmonicLogRatioDerivative z
    let y:=c30rTod5HarmonicLogSpatialReceiver z
    have all:G z=D.transpose*B y*D:=by
      have a:=c30rTod5_the_log_harmonic_gram_has_the_exact_true_diagonal_column_factors B z
      have p:(actualAxisRepack (c30rTod5HarmonicLogRatioShape z)).2=c30rTod5HarmonicLogSpatialReceiver z:=by
        apply PiLp.ext
        intro i
        change (c30rTod5HarmonicLogRatioShape z) i.succ=_
        fin_cases i <;> simp [c30rTod5HarmonicLogRatioShape,c30rTod5HarmonicLogSpatialReceiver,eAxis,endUnitAxis]
      dsimp only at a
      rw [p] at a
      exact a
    have de: (D.det)^2*(B y).det < 0 := by
      have d: (G z).det<0 := (R z Z).1
      rw [all,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose] at d
      nlinarith only [d, show (D.det)^2 * (B y).det = D.det * (B y).det * D.det from by ring]
    have D0:D.det≠0:=by
      intro H
      rw [H,zero_pow (by decide : (2:ℕ)≠0),zero_mul] at de
      exact (lt_irrefl _ de)
    have B0:(B y).det<0:=by
      by_contra! n
      exact (not_lt_of_ge (mul_nonneg (sq_nonneg D.det) n)) de
    have slot(i j:Ix3): |B y i.succ j.succ-(1:Matrix Ix3 Ix3 ℝ) i j|≤1/18:=by
      have e:originalRestFlatMetric i.succ j.succ=(1:Matrix Ix3 Ix3 ℝ) i j:=by
        fin_cases i <;> fin_cases j <;> norm_num [originalRestFlatMetric,Matrix.diagonal_apply,Matrix.one_apply]
      rw [←e]
      exact (close y (into Z) i.succ j.succ).trans ε1
    obtain ⟨_,J,Jr⟩:=
      c30rTod5_positive_cartesian_spatial_slots_at_their_true_flat_scale_pay_all_lorentz_legs_before_any_maximal_graph
        (B y) 1 zero_lt_one (sy y (into Z)) B0 (by simpa only [one_mul] using slot)
    obtain ⟨L,Lr⟩:=c30rLead14_written_nonsingular_matrix_is_its_own_continuous_coordinate_equiv
      D (isUnit_iff_ne_zero.mpr D0)
    refine ⟨L.trans J,?_⟩
    intro u v
    have pair:chartB G z u v=actualFillingPair4 (G z) v u:=by
      rw [chartB_eval]
      unfold actualFillingPair4
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [pair,all,actualFilling_matrix_pair_same_congruence,←Lr,←Lr,Jr]
    change graphMinkowskiPair (J (L v)) (J (L u))=graphMinkowskiPair (J (L u)) (J (L v))
    simp only [graphMinkowskiPair]
    exact congrArg₂ (· + ·) (congrArg Neg.neg (mul_comm _ _))
      (Finset.sum_congr rfl (fun _ _=>mul_comm _ _))
  refine ⟨gS,fun z Z=>⟨sym z (inc Z),Lor z (inc Z)⟩,?_⟩
  intro z Z
  have c:=close _ (into Z) 0 0
  have a:G z 0 0=B (c30rTod5HarmonicLogSpatialReceiver z) 0 0:=by
    simp [G,c30rTod5HarmonicLogWrittenMetric,c30rTod5HarmonicLogWrittenEntryFactor,c30rTod5HarmonicLogAxisFactor]
  have c₀:originalRestFlatMetric 0 0= -1:=rfl
  rw [c₀,sub_neg_eq_add,←a] at c
  exact ⟨(R z Z).1, by linarith only [(le_abs_self _).trans c,ε1],(R z Z).2.2⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_normalized_cartesian_buffer_pays_its_genuine_logarithmic_wall_complete_lorentz_frame_and_joint_weighted_price
