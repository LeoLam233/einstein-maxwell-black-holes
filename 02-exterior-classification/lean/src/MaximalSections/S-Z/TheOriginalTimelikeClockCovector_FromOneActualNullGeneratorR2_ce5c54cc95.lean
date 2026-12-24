import TOD6_OTHER_END_ACTUAL_TWO_GENUINE_FUTURE_TIMELIKE_OBSERVERS_TEST_THE_SAME_ORIGINAL_CAUSAL_TIME_ORIENTATION_FOR_EVERY_VECTOR_IN_THE_CLOSED_LIGHT_CONE_R2

namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

private theorem originalMetricSignSymmetry
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (v w:TVec p) :
    H.g p v w=H.g p w v := by
  obtain ⟨A,f⟩:=H.lorentz p
  rw [f v w,f w v]
  simp only [mul_comm]

private theorem originalFuturePairNegative
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (v W:TVec p)
    (V : FutureCausal H.g H.timeDirection p v)
    (W₀ : FutureTimelike H.g H.timeDirection p W) :
    H.g p v W<0 := by
  by_contra! bad
  have vn : v≠0 := by intro e; have h:=V.2; rw [e,map_zero,zero_apply] at h; exact (lt_irrefl 0) h
  have neq : H.g p v W≠0 := by
    intro e
    exact (not_lt_of_ge (actualLorentz_causalPerp_nonnegative H.g H.lorentz p v W vn V.1 e)) W₀.1
  have gp : 0<H.g p v W := lt_of_le_of_ne bad (Ne.symm neq)
  have sq : H.g p (-v) (-v)≤0:=by simpa only [map_neg,neg_apply,neg_neg] using V.1
  have sign : H.g p (-v) W<0 := by simpa only [map_neg,neg_apply] using neg_neg_of_pos gp
  have back:FutureCausal H.g H.timeDirection p (-v):=
    H.the_true_future_causal_cone_test_for_a_nonzero_causal_vector_is_unchanged_when_the_given_future_timelike_observer_is_replaced_by_the_original_global_time_direction
      p (-v) W W₀ sq sign
  have origin : -H.g p v (H.timeDirection p)<0 := by simpa only [map_neg,neg_apply] using back.2
  linarith only [origin,V.2]

/-- A true timelike metric dual need not have its time orientation imposed
by coordinates. One positive evaluation on a real future null column
selects the future time orientation of the physical covector and hence
all its strictly positive evaluations. -/
theorem c30rTod5_one_genuine_future_null_column_orients_the_whole_dual_cone_of_its_same_original_timelike_clock
    (H:ClassificationInput (M:=M) (S:=S)) (p:M)
    (T : TVec p→L[ℝ]ℝ) (u n : TVec p)
    (dual : ∀ v,T v=H.g p u v) (time : H.g p u u<0)
    (realFuture : FutureCausal H.g H.timeDirection p n) (orient : 0<T n) :
    ∀ v,FutureCausal H.g H.timeDirection p v→0<T v := by
  let w := H.timeDirection p
  have wn : w≠0 := by
    intro e
    have ht : H.g p w w<0 := H.timelike_direction p
    exact (lt_irrefl (0:ℝ)) (by simpa [e] using ht)
  have un : H.g p u w≠0 := by
    intro zero
    have sym : H.g p w u=0:=(originalMetricSignSymmetry H p w u).trans zero
    exact (not_lt_of_ge
      (actualLorentz_causalPerp_nonnegative H.g H.lorentz p w u wn (H.timelike_direction p).le sym)) time
  have ups:0<H.g p u w:=by
    by_contra! bad
    have F : FutureTimelike H.g H.timeDirection p u :=
      ⟨time,lt_of_le_of_ne bad un⟩
    have nU := originalFuturePairNegative H p n u realFuture F
    rw [dual,originalMetricSignSymmetry H p u n] at orient
    exact (not_lt_of_ge nU.le) orient
  have D : FutureTimelike H.g H.timeDirection p (-u) := by
    refine ⟨?_,?_⟩
    · simpa only [map_neg,neg_apply,neg_neg] using time
    · simpa only [map_neg,neg_apply] using neg_neg_of_pos ups
  intro v V
  have q := originalFuturePairNegative H p v (-u) V D
  rw [map_neg,originalMetricSignSymmetry H p v u,←dual] at q
  exact neg_neg_iff_pos.mp q

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_genuine_future_null_column_orients_the_whole_dual_cone_of_its_same_original_timelike_clock