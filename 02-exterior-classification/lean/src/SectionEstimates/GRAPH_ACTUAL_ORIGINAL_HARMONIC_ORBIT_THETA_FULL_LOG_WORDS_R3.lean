import TOD4_GRAPH_ACTUAL_OUTER_SAME_HARMONIC_PHYSICAL_STATE_PURE_ALL_WORDS_R6
import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_FINITE_SLOT_SMOOTH_COEFFICIENT_PURE_WORDS_R2
import TOD4_GRAPH_ACTUAL_REST_CARTESIAN_WEIGHTED_CONSTANT_AND_POWER_TRADE_R4
import integration_tod3.RestActualHarmonicOrbitShiftExact

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
open EMClassification.Tod3.RestHarmonic EMClassification.Tod3.RestNewton
noncomputable section

set_option maxHeartbeats 1800000 in
/-- The actual harmonic stationary shift theta is order two, with
the sharp logarithm, in the original Cartesian coordinates. Its
division by the same positive physical Killing norm is performed
on the genuine fixed compact scalar room around its limit one. -/
theorem actualOuter_same_original_harmonic_orbit_shift_has_all_order_two_log_words
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V) :
    ∀ j : Ix3,actualOuterAllCartesianWeightedRates
      (fun x=>restActualPhysicalOrbitShift C.metric (restTimeWrittenSlice τ x) j) 2 actualOuterLogWeight := by
  intro j
  let a : RestPhysicalComponent := .inl (0,0)
  let g := C.state τ a
  let z := restTimeWrittenSlice τ
  let P : SpaceModel→Unit→ℝ := fun x _=>1-g x
  let Q := fun x=>C.metric (z x) 0 j.succ
  let J := fun u : Unit→ℝ=>(u ())⁻¹
  let O : Set (Unit→ℝ) := {u | 0<u ()}
  let K := closedBall (fun _ : Unit=>(1:ℝ)) (1/2)
  obtain ⟨A,A0,D⟩ := rest_actual_critical_native_state_has_common_pure_C1 L
  let R := max (max S (max (2*L.radius) 1)) (2*A)
  let U := restActualExteriorOpen R
  have TU (x : SpaceModel) (X : x∈U) : z x∈V := tail x
    (((le_max_left S _).trans (le_max_left _ _)).trans_lt X)
  have GS : ContDiffOn ℝ ∞ g U := rest_original_stationary_state_smooth C τ a U TU
  have QS : ContDiffOn ℝ ∞ Q U :=
    (C.metricSmooth 0 j.succ).comp ((contDiff_const.add restSpatialToSpaceTime.contDiff).contDiffOn) TU
  have PS : ContDiffOn ℝ ∞ P U := contDiffOn_pi.2 (fun _=>contDiffOn_const.sub GS)
  have p : actualOuterAllCartesianWeightedRates g 1 actualOuterPureWeight :=
    (actualOuter_same_critical_chart_full_physical_state_and_mixed_rates L tail).1 a
  have PM (u : Unit) : actualOuterAllCartesianWeightedRates (fun x=>P x u) 0 (fun _=>1) := by
    have pg := actualOuter_same_pure_weight_can_weaken_order g 0 1 (by decide) p
    have ng : actualOuterAllCartesianWeightedRates (fun x=>(-1:ℝ)*g x) 0 actualOuterPureWeight :=
      actualOuter_same_pure_word_rates_multiply R _ _ 0 0 contDiffOn_const GS
        (actualOuter_same_constant_has_pure_order_zero (-1)) pg
    refine actualOuter_same_weighted_word_rate_congr_on_end R (fun x=>1+(-1:ℝ)*g x) _ 0 actualOuterPureWeight
      (fun x _=>by change 1+(-1:ℝ)*g x=1-g x; ring) ?_
    exact actualOuter_same_weighted_word_rate_add_on_end R _ _ 0 actualOuterPureWeight
      contDiffOn_const (contDiffOn_const.mul GS) (actualOuter_same_constant_has_pure_order_zero 1) ng
  let coord : (Unit→ℝ)→L[ℝ]ℝ := ContinuousLinearMap.proj ()
  have Oo : IsOpen O := isOpen_lt continuous_const coord.continuous
  have KO : K⊆O := by
    intro u W
    have h : ‖u-(fun _ : Unit => (1:ℝ))‖≤1/2 := by
      simpa only [K,mem_closedBall,dist_eq_norm] using W
    have o := (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1/2)).1 h ()
    change ‖u ()-1‖≤1/2 at o
    rw [Real.norm_eq_abs] at o
    change 0<u ()
    linarith only [(abs_le.mp o).1]
  have JS : ContDiffOn ℝ ∞ J O := coord.contDiff.contDiffOn.inv (fun u U=>ne_of_gt U)
  have Jmap : MapsTo P U K := by
    intro x X
    have SX : max (2*L.radius) 1<‖x‖ := ((le_max_right S _).trans (le_max_left _ _)).trans_lt X
    have r0 : 0<‖x‖ := zero_lt_one.trans ((le_max_right _ _).trans_lt SX)
    have B : A/‖x‖≤1/2 := (div_le_iff₀ r0).2
      (by linarith only [(le_max_right (max S _) (2*A)).trans X.le])
    rw [show K=closedBall (fun _ : Unit=>(1:ℝ)) (1/2) from rfl,mem_closedBall,dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1/2)).2
    intro u
    change ‖1-g x-1‖≤1/2
    rw [show (1:ℝ)-g x-1= -(g x) by ring,Real.norm_eq_abs,abs_neg]
    exact (D x SX a).1.trans B
  have ir : actualOuterAllCartesianWeightedRates (J∘P) 0 actualOuterPureWeight :=
    actualOuter_same_native_smooth_compact_coefficient_has_pure_all_words P R PS PM
      J O K Oo (isCompact_closedBall _ _) KO JS Jmap
  have iS : ContDiffOn ℝ ∞ (J∘P) U := JS.comp PS (Jmap.mono_right KO)
  have qr := (actualOuter_same_critical_chart_full_physical_state_and_mixed_rates L tail).2 j
  have minusQ : actualOuterAllCartesianWeightedRates (fun x=>(-1:ℝ)*Q x) 2 actualOuterLogWeight :=
    actualOuter_same_pure_log_word_rates_multiply R _ _ 0 2 contDiffOn_const QS
      (actualOuter_same_constant_has_pure_order_zero (-1)) qr
  refine actualOuter_same_weighted_word_rate_congr_on_end R (fun x=>(J∘P) x*((-1:ℝ)*Q x)) _ 2 actualOuterLogWeight
    (fun x _=>?_ ) (actualOuter_same_pure_log_word_rates_multiply R _ _ 0 2 iS (contDiffOn_const.mul QS) ir minusQ)
  have gf : 1-g x= -(C.metric (z x) 0 0) := by
    change 1-(C.metric (z x) 0 0-originalRestFlatMetric 0 0)=_
    simp [originalRestFlatMetric]
  change (1-g x)⁻¹*((-1:ℝ)*Q x)= -Q x / (-(C.metric (z x) 0 0))
  rw [gf,div_eq_mul_inv]
  ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_original_harmonic_orbit_shift_has_all_order_two_log_words

