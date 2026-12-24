import TOD4_GRAPH_ACTUAL_OUTER_SAME_HARMONIC_PHYSICAL_STATE_PURE_ALL_WORDS_R6
import TOD4_GRAPH_ACTUAL_REST_CARTESIAN_WEIGHTED_CONSTANT_AND_POWER_TRADE_R4
import TOD4_GRAPH_ACTUAL_SAME_CORRECTED_TWIST_EXACT_GRADED_SPATIAL_SPLIT

open Set Filter Function Metric
open scoped Topology ContDiff BigOperators
namespace EMClassification.Tod4
open EMClassification.Tod3.RestHarmonic
noncomputable section

theorem actualOuter_same_weighted_word_rate_sub_in_pure_or_log_end
    (R : ℝ) (f g : SpaceModel→ℝ) (k : ℕ) (W : SpaceModel→ℝ)
    (F : ContDiffOn ℝ ∞ f (restActualExteriorOpen R))
    (G : ContDiffOn ℝ ∞ g (restActualExteriorOpen R))
    (P : actualOuterAllCartesianWeightedRates f k W)
    (Q : actualOuterAllCartesianWeightedRates g k W) :
    actualOuterAllCartesianWeightedRates (fun x=>f x-g x) k W := by
  have H : actualOuterAllCartesianWeightedRates (fun x=> -g x) k W := by
    simpa only [zero_add,actualOuterPureWeight,one_mul,neg_one_mul] using
      actualOuter_same_all_cartesian_weighted_rates_multiply R (fun _=> -1) g 0 k actualOuterPureWeight W
        contDiffOn_const G (actualOuter_same_constant_has_pure_order_zero (-1)) Q
  simpa only [sub_eq_add_neg] using
    actualOuter_same_weighted_word_rate_add_on_end R f (fun x=> -g x) k W F G.neg P H

set_option maxHeartbeats 1300000 in
/-- The physical written Komar curl has pure order two in every slot,
and the original three spatial curl slots have the sharper order
three logarithmic price. The actual time differentiation vanishes
by the same stationary field; no unrelated magnetic variable is used. -/
theorem actualOuter_same_critical_chart_Komar_curl_native_graded_words
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V) :
    (∀ i j : Ix4,actualOuterAllCartesianWeightedRates
      (fun x=>restWrittenTimeExterior C.metric (restTimeWrittenSlice τ x) i j) 2 actualOuterPureWeight) ∧
    ∀ i j : Ix3,actualOuterAllCartesianWeightedRates
      (fun x=>restWrittenTimeExterior C.metric (restTimeWrittenSlice τ x) i.succ j.succ) 3 actualOuterLogWeight := by
  let U := restActualExteriorOpen S
  have O : IsOpen U := rest_actual_exterior_isOpen S
  have Xu (x : SpaceModel) (X : x∈U) : restTimeWrittenSlice τ x∈V := tail x X
  obtain ⟨state,mixed⟩ := actualOuter_same_critical_chart_full_physical_state_and_mixed_rates L tail
  let F := fun (a j : Ix4) x=>restWrittenMetricFirst C.metric (restTimeWrittenSlice τ x) a 0 j
  have sk (j : Ix4) : ContDiffOn ℝ ∞ (C.state τ (Sum.inl (0,j))) U :=
    rest_original_stationary_state_smooth C τ (Sum.inl (0,j)) U Xu
  have rz (a : Ix3) (j : Ix4) :
      EqOn (graphDir (endUnitAxis a) (C.state τ (Sum.inl (0,j)))) (F a.succ j) U := by
    intro x X
    exact (rest_actual_stationary_spatial_jet_same_state C τ x (Xu x X) (a,Sum.inl (0,j))).symm
  have RS (a j : Ix4) : ContDiffOn ℝ ∞ (F a j) U := by
    refine Fin.cases ?_ (fun m=>?_ ) a
    · exact contDiffOn_const.congr (fun x X=>C.stationaryMetric _ (Xu x X) 0 j)
    · exact (rest_actual_ordinary_direction_smooth_on_open U O (C.state τ (Sum.inl (0,j))) (sk j) m).congr
        (fun x X=>(rz m j X).symm)
  have pure (a j : Ix4) : actualOuterAllCartesianWeightedRates (F a j) 2 actualOuterPureWeight := by
    refine Fin.cases ?_ (fun m=>?_ ) a
    · exact actualOuter_same_weighted_word_rate_congr_on_end S _ _ 2 actualOuterPureWeight
        (fun x X=>(C.stationaryMetric _ (Xu x X) 0 j).symm) (actualOuter_same_weighted_word_rate_zero _ _)
    · exact actualOuter_same_weighted_word_rate_congr_on_end S _ _ 2 actualOuterPureWeight (rz m j)
        (actualOuter_same_all_cartesian_rate_derivative _ 1 actualOuterPureWeight (state (Sum.inl (0,j))) m)
  have sharper (i j : Ix3) : actualOuterAllCartesianWeightedRates (F i.succ j.succ) 3 actualOuterLogWeight := by
    let v := fun x=>C.metric (restTimeWrittenSlice τ x) 0 j.succ
    have E : EqOn (graphDir (endUnitAxis i) v) (F i.succ j.succ) U := by
      intro x X
      exact rest_actual_on_same_slice_spatial_derivative (fun z=>C.metric z 0 j.succ) τ x
        (((C.metricSmooth 0 j.succ).contDiffAt (C.isOpen.mem_nhds (Xu x X))).differentiableAt (by simp)) i
    exact actualOuter_same_weighted_word_rate_congr_on_end S _ _ 3 actualOuterLogWeight
      E (actualOuter_same_all_cartesian_rate_derivative v 2 actualOuterLogWeight (mixed j) i)
  exact ⟨fun i j=>actualOuter_same_weighted_word_rate_sub_in_pure_or_log_end S (F i j) (F j i)
    2 actualOuterPureWeight (RS i j) (RS j i) (pure i j) (pure j i),
    fun i j=>actualOuter_same_weighted_word_rate_sub_in_pure_or_log_end S (F i.succ j.succ) (F j.succ i.succ)
    3 actualOuterLogWeight (RS _ _) (RS _ _) (sharper i j) (sharper j i)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_weighted_word_rate_sub_in_pure_or_log_end
#print axioms EMClassification.Tod4.actualOuter_same_critical_chart_Komar_curl_native_graded_words

