import C30RLead14PhysicalVerticalPressureR2
import TOD4_GRAPH_ACTUAL_OBSERVER_PHYSICAL_JETS_R6

namespace EMClassification.Tod4
open Set Function Filter Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.StationaryTransform
open scoped Topology ContDiff BigOperators
noncomputable section

theorem c30rLead14_minkowski_timelike_has_nonzero_time (u : SpaceTimeModel)
    (T : graphMinkowskiPair u u<0) : u 0≠0 := by
  intro U
  have S : 0≤∑ i : Ix3,u i.succ*u i.succ :=
    Finset.sum_nonneg (fun _ _=>mul_self_nonneg _)
  change -(u 0*u 0)+∑ i : Ix3,u i.succ*u i.succ<0 at T
  rw [U,zero_mul,neg_zero,zero_add] at T
  exact (not_lt_of_ge S) T

theorem c30rLead14_minkowski_sign_neg_read (u v : SpaceTimeModel) :
    graphMinkowskiPair (-u) v= -graphMinkowskiPair u v ∧
    graphMinkowskiPair u (-v)= -graphMinkowskiPair u v ∧
    graphMinkowskiPair (-u) (-v)=graphMinkowskiPair u v := by
  constructor
  · unfold graphMinkowskiPair
    simp only [PiLp.neg_apply,neg_mul,Finset.sum_neg_distrib]
    ring
  constructor
  · unfold graphMinkowskiPair
    simp only [PiLp.neg_apply,mul_neg,Finset.sum_neg_distrib]
    ring
  · unfold graphMinkowskiPair
    simp only [PiLp.neg_apply,neg_mul_neg]

/-- Two true timelike directions with negative physical pairing
belong to exactly the same time component. -/
theorem c30rLead14_minkowski_negative_pair_has_the_same_time_sign
    (u v : SpaceTimeModel) (U : graphMinkowskiPair u u<0) (V : graphMinkowskiPair v v<0)
    (P : graphMinkowskiPair u v<0) :
    (0<u 0∧0<v 0)∨(u 0<0∧v 0<0) := by
  rcases lt_or_gt_of_ne (c30rLead14_minkowski_timelike_has_nonzero_time u U) with um | up
  · rcases lt_or_gt_of_ne (c30rLead14_minkowski_timelike_has_nonzero_time v V) with vm | vp
    · exact Or.inr ⟨um,vm⟩
    · have a : 0<(-u) 0 := neg_pos.mpr um
      have uu : graphMinkowskiPair (-u) (-u)<0 := (c30rLead14_minkowski_sign_neg_read u u).2.2 ▸ U
      have k := graphMinkowski_same_time_pair_negative (-u) v a vp uu V
      rw [(c30rLead14_minkowski_sign_neg_read u v).1] at k
      linarith only [k,P]
  · rcases lt_or_gt_of_ne (c30rLead14_minkowski_timelike_has_nonzero_time v V) with vm | vp
    · have a : 0<(-v) 0 := neg_pos.mpr vm
      have vv : graphMinkowskiPair (-v) (-v)<0 := (c30rLead14_minkowski_sign_neg_read v v).2.2 ▸ V
      have k := graphMinkowski_same_time_pair_negative u (-v) up a U vv
      rw [(c30rLead14_minkowski_sign_neg_read u v).2.1] at k
      linarith only [k,P]
    · exact Or.inl ⟨up,vp⟩

theorem c30rLead14_actual_clock_observer_pairs_with_the_original_clock
    (G : Cov2) (σ : SpaceTimeModel→ℝ) (x a : SpaceTimeModel)
    (D : IsUnit (G x).det) :
    chartB G x a (graphActualTemporalObserver G σ x)=
      -(graphActualClockSquare G σ x)^(-(1/2):ℝ)*fderiv ℝ σ x a := by
  unfold graphActualTemporalObserver
  rw [map_smul,smul_eq_mul,actualGraph_clockGradient_written G σ x D]

/-- The real temporal differential decides the sign of both the old
normal and the new time axis, without prior choice of a common Lorentz
frame. This is the missing orientation clause of the physical room. -/
theorem c30rLead14_original_clock_positivity_produces_a_common_future_Lorentz_frame
    (G : Cov2) (σ : SpaceTimeModel→ℝ) (x n W : SpaceTimeModel)
    (D : IsUnit (G x).det) (Q : 0<graphActualClockSquare G σ x)
    (I : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (F : ∀ a b,chartB G x a b=graphMinkowskiPair (I a) (I b))
    (C : chartB G x n n<0) (T : chartB G x W W<0)
    (n₀ : 0<fderiv ℝ σ x n) (W₀ : 0<fderiv ℝ σ x W) :
    ∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      (∀ a b,chartB G x a b=graphMinkowskiPair (J a) (J b)) ∧
      (0<J n 0)∧0<J W 0 := by
  let V := graphActualTemporalObserver G σ x
  have vt : graphMinkowskiPair (I V) (I V)<0 := by
    rw [←F,show V=graphActualTemporalObserver G σ x from rfl,
      actualGraph_temporalObserver_unit G σ x D Q]
    norm_num
  have nT : graphMinkowskiPair (I n) (I n)<0 := (F n n) ▸ C
  have wT : graphMinkowskiPair (I W) (I W)<0 := (F W W) ▸ T
  have np : graphMinkowskiPair (I n) (I V)<0 := by
    rw [←F,show V=graphActualTemporalObserver G σ x from rfl,
      c30rLead14_actual_clock_observer_pairs_with_the_original_clock G σ x n D]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.rpow_pos_of_pos Q _)) n₀
  have wp : graphMinkowskiPair (I W) (I V)<0 := by
    rw [←F,show V=graphActualTemporalObserver G σ x from rfl,
      c30rLead14_actual_clock_observer_pairs_with_the_original_clock G σ x W D]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.rpow_pos_of_pos Q _)) W₀
  rcases c30rLead14_minkowski_negative_pair_has_the_same_time_sign (I n) (I V) nT vt np with pos | neg
  · rcases c30rLead14_minkowski_negative_pair_has_the_same_time_sign (I W) (I V) wT vt wp with w | w
    · exact ⟨I,F,pos.1,w.1⟩
    · exact (lt_asymm pos.2 w.2).elim
  · rcases c30rLead14_minkowski_negative_pair_has_the_same_time_sign (I W) (I V) wT vt wp with w | w
    · exact (lt_asymm w.2 neg.2).elim
    · let J : SpaceTimeModel≃L[ℝ]SpaceTimeModel := I.trans (ContinuousLinearEquiv.neg ℝ)
      have hj (a : SpaceTimeModel) : J a = -(I a) := by
        simp only [J,ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.neg_apply]
      refine ⟨J,?_,?_,?_⟩
      · intro a b
        rw [hj,hj,(c30rLead14_minkowski_sign_neg_read (I a) (I b)).2.2]
        exact F a b
      · rw [hj,PiLp.neg_apply]
        exact neg_pos.mpr neg.1
      · rw [hj,PiLp.neg_apply]
        exact neg_pos.mpr w.1

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_original_clock_positivity_produces_a_common_future_Lorentz_frame
