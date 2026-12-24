import C30RTod5TheSamePhysicalHarmonicTailsGiveAFillingFlatFrameAndNoSpuriousTimeNormalizationR3
import C30RTod5TheActualFourNativeMetricRowsGiveTheirOwnUniformBilinearBoundWithoutChangingTheCoframe
import TOD2_FORWARD_KN_ACTUAL_A_GENUINE_NEGATIVE_INVERSE_NORM_OF_THE_FOUR_RADIAL_COVECTOR_ROWS_PRODUCES_THE_TRUE_TIMELIKE_DUAL_OF_THE_PHYSICAL_SCALAR_ITSELF_UNDER_A_REAL_CHART_M76
import TOD6_OTHER_END_ACTUAL_TWO_GENUINE_FUTURE_TIMELIKE_OBSERVERS_TEST_THE_SAME_ORIGINAL_CAUSAL_TIME_ORIENTATION_FOR_EVERY_VECTOR_IN_THE_CLOSED_LIGHT_CONE_R2

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.Recovery
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false

local notation "N" => ℝ×SpaceModel

private theorem c30rTod5_actual_harmonic_native_pair_flat_spatial (w:SpaceModel) :
    frameTwoEval originalRestFlatMetric (actualAxisRepack.symm (0,w)).ofLp
      (actualAxisRepack.symm (0,w)).ofLp=‖w‖^2 := by
  have t : actualAxisRepack.symm (0,w) 0=0 := rfl
  have s (i:Ix3) : actualAxisRepack.symm (0,w) i.succ=w i := rfl
  have pair (i:Ix3) :
      (originalRestFlatMetric *ᵥ (actualAxisRepack.symm (0,w)).ofLp) i.succ=w i := by
    change (∑ j:Ix4,originalRestFlatMetric i.succ j*(actualAxisRepack.symm (0,w)).ofLp j)=_
    rw [Fin.sum_univ_succ]
    simp only [t,mul_zero,zero_add,s,rest_original_flat_spatial_slot,ite_mul,one_mul,zero_mul]
    simp
  unfold frameTwoEval dotProduct
  rw [Fin.sum_univ_succ]
  simp only [t,zero_mul,zero_add,s,pair]
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl (fun i _=>by ring)

private theorem c30rTod5_actual_harmonic_native_slot_bound (v:N) (i:Ix4) :
    |actualAxisRepack.symm v i|≤‖v‖ := by
  refine Fin.cases ?_ (fun j=>?_) i
  · change |v.1|≤‖v‖
    rw [Prod.norm_def,Real.norm_eq_abs]
    exact le_max_left _ _
  · change |v.2 j|≤‖v‖
    rw [←Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (p:=2) v.2 j).trans (le_max_right ‖v.1‖ ‖v.2‖)

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

private theorem c30rTod5_future_causal_pairs_negative_with_the_same_original_timelike_column
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (v W:TVec p)
    (V:FutureCausal H.g H.timeDirection p v) (W₀:FutureTimelike H.g H.timeDirection p W) :
    H.g p v W<0 := by
  by_contra! bad
  have vn : v≠0 := by
    intro e
    have h:=V.2
    rw [e,map_zero,ContinuousLinearMap.zero_apply] at h
    exact (lt_irrefl 0) h
  have n : H.g p v W≠0 := fun h=>
    (not_lt_of_ge (actualLorentz_causalPerp_nonnegative H.g H.lorentz p v W vn V.1 h)) W₀.1
  have s : H.g p (-v) W<0 := by
    simpa only [map_neg,ContinuousLinearMap.neg_apply] using neg_neg_of_pos (lt_of_le_of_ne bad n.symm)
  have q : H.g p (-v) (-v)≤0 := by simpa only [map_neg,ContinuousLinearMap.neg_apply,neg_neg] using V.1
  have f := H.the_true_future_causal_cone_test_for_a_nonzero_causal_vector_is_unchanged_when_the_given_future_timelike_observer_is_replaced_by_the_original_global_time_direction
    p (-v) W W₀ q s
  have e : -(H.g p v (H.timeDirection p))<0 := by simpa only [map_neg,ContinuousLinearMap.neg_apply] using f.2
  linarith only [e,V.2]

/-- The true original Killing column at the far end is future timelike.
Once the spatial columns in that same actual frame are positive, every
future causal vector has a positive first component in it. This argument
does not assume the original stationary clock's dual is already temporal. -/
theorem c30rTod5_the_positive_spatial_block_and_future_stationary_first_leg_orient_every_true_causal_vector
    (H:ClassificationInput (M:=M) (S:=S)) (p:M)
    (L:(ℝ×SpaceModel)→L[ℝ]SpaceTimeModel) (d:ℝ) (dp:0<d)
    (one:FutureTimelike H.g H.timeDirection p (L (1,0)))
    (space:∀ v:SpaceModel,d*‖v‖^2≤H.g p (L (0,v)) (L (0,v))) :
    ∀ v:N,FutureCausal H.g H.timeDirection p (L v)→0<v.1 := by
  intro v V
  let W : TVec p := L (1,0)
  let X : TVec p := L v
  let Y : TVec p := L (0,v.2)
  have gX : H.g p X X≤0 := V.1
  have gW : H.g p W W<0 := one.1
  have q : H.g p X W<0 := c30rTod5_future_causal_pairs_negative_with_the_same_original_timelike_column H p X W V one
  have sy : H.g p W X=H.g p X W := actualMetric_symmetry H.g H.lorentz p W X
  have Yeq : Y=X-v.1 • W := by
    change L (0,v.2)=L v-v.1 • L (1,0)
    rw [←map_smul,←map_sub]
    congr 1
    exact Prod.ext (by change 0=v.1-v.1*1;ring) (by change v.2=v.2-v.1 • (0:SpaceModel);simp)
  by_contra! no
  have y0 := space v.2
  have gY : H.g p Y Y≤0 := by
    simp only [Yeq,map_sub,map_smul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,sy]
    have qn : 0≤v.1*H.g p X W := mul_nonneg_of_nonpos_of_nonpos no q.le
    have wn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg v.1) gW.le
    nlinarith only [gX,qn,wn]
  have vse : v.2=0 := by
    by_contra h
    have hn := norm_pos_iff.mpr h
    exact (not_lt_of_ge (y0.trans gY)) (mul_pos dp (sq_pos_of_pos hn))
  have Xeq : X=v.1 • W := by
    change L v=v.1 • L (1,0)
    rw [←map_smul]
    congr 1
    exact Prod.ext (by change v.1=v.1*1;ring) (by change v.2=v.1 • (0:SpaceModel); rw [smul_zero]; exact vse)
  rw [Xeq,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul] at q
  exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos no gW.le)) q

/-- Stable, explicit flat bounds in the native harmonic coframe, while the
bilinear map on the left is still the actual original pulled metric. -/
theorem c30rTod5_a_far_original_harmonic_room_has_a_positive_spatial_block_and_bounded_full_pair_in_its_unchanged_written_four_axes
    (B : N→L[ℝ]N→L[ℝ]ℝ) (G : Cov2) (z:SpaceTimeModel)
    (slots:∀ i j,|G z i j-originalRestFlatMetric i j|≤(1/32:ℝ))
    (read:∀ u v,B u v=frameTwoEval (G z) (actualAxisRepack.symm u).ofLp (actualAxisRepack.symm v).ofLp) :
    ‖B‖≤32 ∧ ∀ w:SpaceModel,(1/2:ℝ)*‖w‖^2≤B (0,w) (0,w) := by
  let I : N→Ix4→ℝ:=fun v=>(actualAxisRepack.symm v).ofLp
  have grad : ∀i j,|G z i j|≤2 := by
    intro i j
    have base : |originalRestFlatMetric i j|≤1 := by
      fin_cases i <;> fin_cases j <;> norm_num [originalRestFlatMetric]
    rw [←sub_add_cancel (G z i j) (originalRestFlatMetric i j)]
    exact (abs_add_le _ _).trans ((add_le_add (slots i j) base).trans (by norm_num))
  have b := c30rTod5_the_actual_four_native_metric_slots_bound_the_operator_norm_in_the_same_physical_columns
    B (G z) I 2 1 (by norm_num) zero_le_one read grad
    (fun v i=>by simpa only [one_mul] using c30rTod5_actual_harmonic_native_slot_bound v i)
  refine ⟨by norm_num at b ⊢;exact b,?_⟩
  intro w
  let x := I (0,w)
  have Z (i:Ix4) : |x i|≤‖w‖ := by
    have e := c30rTod5_actual_harmonic_native_slot_bound (0,w) i
    rwa [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] at e
  have V : |frameTwoEval (G z) x x-frameTwoEval originalRestFlatMetric x x|≤(1/2:ℝ)*‖w‖^2 := by
    have E : frameTwoEval (G z) x x-frameTwoEval originalRestFlatMetric x x
        =∑ i:Ix4,x i*(∑ j:Ix4,(G z i j-originalRestFlatMetric i j)*x j) := by
      simp only [frameTwoEval,dotProduct,Matrix.mulVec,sub_mul,Finset.sum_sub_distrib,mul_sub]
    rw [E]
    have inv (i:Ix4) : |∑ j:Ix4,(G z i j-originalRestFlatMetric i j)*x j|≤4*((1/32:ℝ)*‖w‖) := by
      calc
        _≤∑ j:Ix4,|(G z i j-originalRestFlatMetric i j)*x j| := Finset.abs_sum_le_sum_abs _ _
        _≤∑ _j:Ix4,(1/32:ℝ)*‖w‖ := Finset.sum_le_sum (fun j _=>by
          rw [abs_mul];exact mul_le_mul (slots i j) (Z j) (abs_nonneg _) (by norm_num))
        _=_ := by simp
    calc
      _≤∑ i:Ix4,|x i*(∑ j:Ix4,(G z i j-originalRestFlatMetric i j)*x j)| := Finset.abs_sum_le_sum_abs _ _
      _≤∑ _i:Ix4,‖w‖*(4*((1/32:ℝ)*‖w‖)) := Finset.sum_le_sum (fun i _=>by
        rw [abs_mul];exact mul_le_mul (Z i) (inv i) (abs_nonneg _) (norm_nonneg _))
      _=_ := by simp;ring
  rw [read]
  have e := c30rTod5_actual_harmonic_native_pair_flat_spatial w
  change |frameTwoEval (G z) x x-frameTwoEval originalRestFlatMetric x x|≤_ at V
  change frameTwoEval originalRestFlatMetric x x=‖w‖^2 at e
  change (1/2:ℝ)*‖w‖^2≤frameTwoEval (G z) x x
  linarith only [neg_le_of_abs_le V,e]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_positive_spatial_block_and_future_stationary_first_leg_orient_every_true_causal_vector
#print axioms EMClassification.Tod4.c30rTod5_a_far_original_harmonic_room_has_a_positive_spatial_block_and_bounded_full_pair_in_its_unchanged_written_four_axes