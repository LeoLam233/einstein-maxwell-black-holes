import TOD4_GRAPH_ACTUAL_REST_CARTESIAN_GRADED_SUM_AND_RATE_WEAKENING_R3
import integration_tod3.RestActualFullPhysicalLogExpansion

open Set Filter Function Metric
open scoped Topology ContDiff BigOperators
namespace EMClassification.Tod4
open EMClassification.Tod3.RestHarmonic EMClassification.Tod3.RestNewton
noncomputable section

set_option maxHeartbeats 950000 in
/-- All eighteen equations use the same physical normalized metric
and Maxwell potentials. Their remainder sells pure order one for
the whole field, while the mixed time-space slots keep their sharper
order-two logarithmic decay because their actual mass poles vanish. -/
theorem actualOuter_same_critical_chart_full_physical_state_and_mixed_rates
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V) :
    (∀ i,actualOuterAllCartesianWeightedRates (C.state τ i) 1 actualOuterPureWeight) ∧
    ∀ j : Ix3,actualOuterAllCartesianWeightedRates (fun x=>C.metric (restTimeWrittenSlice τ x) 0 j.succ)
      2 actualOuterLogWeight := by
  let R := max S 1
  let O := restActualExteriorOpen R
  have T (x : SpaceModel) (X : x∈O) : restTimeWrittenSlice τ x∈V :=
    tail x ((le_max_left _ _).trans_lt X)
  have N (x : SpaceModel) (X : x∈O) : x≠0 :=
    norm_pos_iff.mp (zero_lt_one.trans ((le_max_right _ _).trans_lt X))
  let μ := fun i : RestPhysicalComponent=>actualRestCriticalCoefficient
    (restOuterFilledTail L.radius (C.state τ i))
  let w := fun i=>restActualCriticalRemainder L i
  have A (i : RestPhysicalComponent) :
      actualOuterAllCartesianWeightedRates (w i) 2 actualOuterLogWeight :=
    (actualOuter_same_remainder_log_rate_conversion _ _).mpr
      (rest_actual_same_critical_field_has_full_log_expansion L tail i)
  have Cw (i : RestPhysicalComponent) : ContDiffOn ℝ ∞ (C.state τ i) O :=
    rest_original_stationary_state_smooth C τ i O T
  have P (i : RestPhysicalComponent) : ContDiffOn ℝ ∞ (restActualPureMonopole (μ i)) O :=
    fun x X=>(rest_actual_pole_smooth_on_nonzero (μ i) x (N x X)).contDiffWithinAt
  refine ⟨?_,?_⟩
  · intro i
    have wr : ContDiffOn ℝ ∞ (w i) O := (Cw i).sub (P i)
    have E : EqOn (fun x=>w i x+restActualPureMonopole (μ i) x) (C.state τ i) O := by
      intro x _
      change (C.state τ i x-restActualPureMonopole (μ i) x)+restActualPureMonopole (μ i) x=_
      ring
    apply actualOuter_same_weighted_word_rate_congr_on_end R _ _ _ _ E
    exact actualOuter_same_weighted_word_rate_add_on_end R _ _ _ _ wr (P i)
      (actualOuter_same_log_weight_can_pay_previous_pure_order _ 1 (A i))
      (actualOuter_same_pole_has_pure_all_word_rate (μ i))
  · intro j
    let k : RestPhysicalComponent := Sum.inl (0,j.succ)
    have μ0 : μ k=0 := ((rest_actual_harmonic_critical_coefficient_is_isotropic L tail).1 j).1
    have Eq : EqOn (w k) (fun x=>C.metric (restTimeWrittenSlice τ x) 0 j.succ) O := by
      intro x _
      change C.metric (restTimeWrittenSlice τ x) 0 j.succ-originalRestFlatMetric 0 j.succ-
        restActualPureMonopole (μ k) x=_
      rw [μ0]
      have FF : originalRestFlatMetric 0 j.succ=0 := by
        exact Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero j).symm
      simp only [FF,restActualPureMonopole,zero_mul,sub_zero]
    exact actualOuter_same_weighted_word_rate_congr_on_end R _ _ 2 actualOuterLogWeight Eq (A k)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_critical_chart_full_physical_state_and_mixed_rates

