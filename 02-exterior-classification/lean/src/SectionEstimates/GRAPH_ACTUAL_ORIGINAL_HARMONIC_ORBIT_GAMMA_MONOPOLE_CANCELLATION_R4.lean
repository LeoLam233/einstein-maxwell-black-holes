import TOD4_GRAPH_ACTUAL_OUTER_SAME_HARMONIC_PHYSICAL_STATE_PURE_ALL_WORDS_R6
import TOD4_GRAPH_ACTUAL_REST_CARTESIAN_WEIGHTED_CONSTANT_AND_POWER_TRADE_R4
import integration_tod3.RestActualHarmonicOrbitShiftExact

open Set Filter Function Metric Matrix
open scoped Topology ContDiff
namespace EMClassification.Tod4
open EMClassification.Tod3.RestHarmonic EMClassification.Tod3.RestNewton
noncomputable section

set_option maxHeartbeats 1600000 in
/-- On the same original harmonic end the entire r⁻¹ metric monopole
cancels out of the physical orbit metric gamma. All actual ordinary
Cartesian derivatives of its flat defect retain the genuine critical
logarithmic order two. This does not manufacture a substitute gamma. -/
theorem actualOuter_same_original_harmonic_orbit_metric_flat_defect_has_all_log_words
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V) :
    ∀ i j : Ix3,
      actualOuterAllCartesianWeightedRates
        (fun x=>restActualPhysicalOrbitMetric C.metric (restTimeWrittenSlice τ x) i j-
          originalRestFlatMetric i.succ j.succ) 2 actualOuterLogWeight := by
  intro i j
  let R := max S 1
  let O := restActualExteriorOpen R
  let tt : RestPhysicalComponent := .inl (0,0)
  let ij : RestPhysicalComponent := .inl (i.succ,j.succ)
  let ti : RestPhysicalComponent := .inl (0,i.succ)
  let tj : RestPhysicalComponent := .inl (0,j.succ)
  let d := originalRestFlatMetric i.succ j.succ
  let w := fun a=>restActualCriticalRemainder L a
  let g := fun a=>C.state τ a
  let m := L.coefficient tt
  have RR (x : SpaceModel) (X : x∈O) : restTimeWrittenSlice τ x∈V :=
    tail x ((le_max_left _ _).trans_lt X)
  have x0 (x : SpaceModel) (X : x∈O) : x≠0 :=
    norm_pos_iff.mp (zero_lt_one.trans ((le_max_right _ _).trans_lt X))
  have CS (a : RestPhysicalComponent) : ContDiffOn ℝ ∞ (g a) O :=
    rest_original_stationary_state_smooth C τ a O RR
  have WS (a : RestPhysicalComponent) : ContDiffOn ℝ ∞ (w a) O :=
    (CS a).sub (fun x X=>(rest_actual_pole_smooth_on_nonzero _ x (x0 x X)).contDiffWithinAt)
  have WR (a : RestPhysicalComponent) : actualOuterAllCartesianWeightedRates (w a) 2 actualOuterLogWeight :=
    (actualOuter_same_remainder_log_rate_conversion _ _).2 (rest_actual_same_critical_field_has_full_log_expansion L tail a)
  have GP := (actualOuter_same_critical_chart_full_physical_state_and_mixed_rates L tail).1
  have Iso := (rest_actual_harmonic_critical_coefficient_is_isotropic L tail).2 i j
  have Mk : L.coefficient ij=d*m := by
    change L.coefficient (.inl (i.succ,j.succ))=d*m
    change L.coefficient (.inl (i.succ,j.succ))=(if i=j then m else 0) at Iso
    rw [Iso]
    by_cases e : i=j
    · have h : d=1 := by
        change originalRestFlatMetric i.succ j.succ=1
        rw [←e]
        fin_cases i <;> norm_num [originalRestFlatMetric]
      rw [ite_eq_left e,h,one_mul]
    · have ee : i.succ≠j.succ := fun h=>e (Fin.succ_inj.mp h)
      have h : d=0 := Matrix.diagonal_apply_ne _ ee
      rw [ite_eq_right e,h,zero_mul]
  let noise := fun x=>w ij x+(-d)*w tt x
  let cross := fun x=>(-1:ℝ)*(g tt x*g ij x)
  let off := fun x=>g ti x*g tj x
  have Sr : ContDiffOn ℝ ∞ noise O := (WS ij).add (contDiffOn_const.mul (WS tt))
  have Sc : ContDiffOn ℝ ∞ cross O := contDiffOn_const.mul ((CS tt).mul (CS ij))
  have So : ContDiffOn ℝ ∞ off O := (CS ti).mul (CS tj)
  have Nr : actualOuterAllCartesianWeightedRates noise 2 actualOuterLogWeight :=
    actualOuter_same_weighted_word_rate_add_on_end R _ _ 2 actualOuterLogWeight (WS ij)
      (contDiffOn_const.mul (WS tt)) (WR ij)
      (actualOuter_same_pure_log_word_rates_multiply R _ _ 0 2 contDiffOn_const (WS tt)
        (actualOuter_same_constant_has_pure_order_zero (-d)) (WR tt))
  have Cr : actualOuterAllCartesianWeightedRates cross 2 actualOuterLogWeight := by
    apply actualOuter_same_pure_weight_can_pay_log_at_same_order _ 2
    exact actualOuter_same_pure_word_rates_multiply R _ _ 0 2 contDiffOn_const ((CS tt).mul (CS ij))
      (actualOuter_same_constant_has_pure_order_zero (-1))
      (actualOuter_same_pure_word_rates_multiply R _ _ 1 1 (CS tt) (CS ij) (GP tt) (GP ij))
  have Or : actualOuterAllCartesianWeightedRates off 2 actualOuterLogWeight :=
    actualOuter_same_pure_weight_can_pay_log_at_same_order _ 2
      (actualOuter_same_pure_word_rates_multiply R _ _ 1 1 (CS ti) (CS tj) (GP ti) (GP tj))
  apply actualOuter_same_weighted_word_rate_congr_on_end R (fun x=>noise x+cross x+off x) _ 2 actualOuterLogWeight
  · intro x _
    let z := restTimeWrittenSlice τ x
    have A : g tt x=C.metric z 0 0+1 := by
      change C.metric z 0 0-originalRestFlatMetric 0 0=C.metric z 0 0+1
      simp [originalRestFlatMetric,sub_eq_add_neg]
    have B : g ij x=C.metric z i.succ j.succ-d := rfl
    have E (a : Ix3) : g (.inl (0,a.succ)) x=C.metric z 0 a.succ := by
      change C.metric z 0 a.succ-originalRestFlatMetric 0 a.succ=_
      have h : originalRestFlatMetric 0 a.succ=0 :=
        Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero a).symm
      rw [h,sub_zero]
    have wt : w tt x=g tt x-m*‖x‖⁻¹ := rfl
    have wi : w ij x=g ij x-(d*m)*‖x‖⁻¹ := by
      change g ij x-L.coefficient ij*‖x‖⁻¹=_
      rw [Mk]
    change w ij x+(-d)*w tt x+(-1)*(g tt x*g ij x)+g ti x*g tj x=
      -(C.metric z 0 0)*C.metric z i.succ j.succ+C.metric z 0 i.succ*C.metric z 0 j.succ-d
    rw [wt,wi,A,B,E i,E j]
    ring
  · exact actualOuter_same_weighted_word_rate_add_on_end R _ _ 2 actualOuterLogWeight (Sr.add Sc) So
      (actualOuter_same_weighted_word_rate_add_on_end R _ _ 2 actualOuterLogWeight Sr Sc Nr Cr) Or

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_original_harmonic_orbit_metric_flat_defect_has_all_log_words

