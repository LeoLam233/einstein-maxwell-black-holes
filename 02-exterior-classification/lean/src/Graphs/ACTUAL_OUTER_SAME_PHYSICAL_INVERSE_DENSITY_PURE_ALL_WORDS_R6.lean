import TOD4_GRAPH_ACTUAL_OUTER_SAME_HARMONIC_PHYSICAL_STATE_PURE_ALL_WORDS_R6
import TOD4_GRAPH_ACTUAL_REST_CARTESIAN_WEIGHTED_CONSTANT_AND_POWER_TRADE_R4
import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_FINITE_SLOT_SMOOTH_COEFFICIENT_PURE_WORDS_R2
import integration_tod3.RestActualTwistCriticalAssembly

open Set Filter Function Metric
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
namespace EMClassification.Tod4
open EMClassification.Tod3.RestHarmonic
noncomputable section

def actualOuterMetricFromTrueSlots (x : (Ix4×Ix4)→ℝ) : RestMetricMatrix :=
  fun i j=>x (i,j)

theorem actualOuter_metric_from_true_slots_is_smooth :
    ContDiff ℝ ∞ actualOuterMetricFromTrueSlots := by
  change ContDiff ℝ ∞ (fun x : (Ix4×Ix4)→ℝ=>fun i : Ix4=>fun j : Ix4=>x (i,j))
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  exact (ContinuousLinearMap.proj (i,j) : ((Ix4×Ix4)→ℝ)→L[ℝ]ℝ).contDiff

set_option maxHeartbeats 1350000 in
/-- The genuine inverse of the same harmonic written metric and its
true sqrt(-det g) density have all original Cartesian pure jets.
The compact parameter set is chosen near the true same flat leading
matrix. In particular there is no extension across det g=0. -/
theorem actualOuter_same_critical_chart_inverse_and_density_all_native_pure_rates
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V) :
    (∀ i j : Ix4,actualOuterAllCartesianWeightedRates (fun x=>((C.metric (restTimeWrittenSlice τ x))⁻¹) i j)
      0 actualOuterPureWeight) ∧
    actualOuterAllCartesianWeightedRates (fun x=>Real.sqrt (-(C.metric (restTimeWrittenSlice τ x)).det))
      0 actualOuterPureWeight := by
  let e : (Ix4×Ix4)→ℝ := fun i=>originalRestFlatMetric i.1 i.2
  let f : SpaceModel→(Ix4×Ix4)→ℝ := fun x i=>C.metric (restTimeWrittenSlice τ x) i.1 i.2
  let D := actualOuterMetricFromTrueSlots ⁻¹' restTimelikeCoefficientDomain
  have Dopen : IsOpen D := restTimelikeCoefficientDomain_open.preimage actualOuter_metric_from_true_slots_is_smooth.continuous
  have eD : e∈D := by
    change originalRestFlatMetric∈restTimelikeCoefficientDomain
    rw [←rest_actual_eta_equals_original_flat]
    exact rest_actual_eta_is_timelike
  obtain ⟨δ,δ0,KD⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Dopen.mem_nhds eD)
  let K := closedBall e δ
  obtain ⟨A,A0,H⟩ := rest_actual_critical_native_state_has_common_pure_C1 L
  let R := max (max S (max (2*L.radius) 1)) (A/δ)
  let U := restActualExteriorOpen R
  have Uo : IsOpen U := rest_actual_exterior_isOpen R
  have TU (x : SpaceModel) (X : x∈U) : restTimeWrittenSlice τ x∈V :=
    tail x (((le_max_left _ _).trans (le_max_left _ _)).trans_lt X)
  have CS (i : Ix4×Ix4) :
      ContDiffOn ℝ ∞ (C.state τ (Sum.inl i)) U := rest_original_stationary_state_smooth C τ (Sum.inl i) U TU
  have eq (i : Ix4×Ix4) :
      (fun x=>C.state τ (Sum.inl i) x+e i)=(fun x=>f x i) := by
    funext x
    change f x i-e i+e i=f x i
    ring
  have FS : ContDiffOn ℝ ∞ f U := by
    apply contDiffOn_pi.mpr
    intro i
    rw [←eq i]
    exact (CS i).add contDiffOn_const
  have FR (i : Ix4×Ix4) :
      actualOuterAllCartesianWeightedRates (fun x=>f x i) 0 (fun _=>1) := by
    have P := (actualOuter_same_critical_chart_full_physical_state_and_mixed_rates L tail).1 (Sum.inl i)
    rw [←eq i]
    exact actualOuter_same_weighted_word_rate_add_on_end R _ _ 0 actualOuterPureWeight
      (CS i) contDiffOn_const (actualOuter_same_pure_weight_can_weaken_order _ 0 1 (by decide) P)
      (actualOuter_same_constant_has_pure_order_zero (e i))
  have fK : MapsTo f U K := by
    intro x X
    have Xr : max (2*L.radius) 1<‖x‖ := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt X
    have r0 : 0<‖x‖ := zero_lt_one.trans ((le_max_right _ _).trans_lt Xr)
    have Ab : A/‖x‖≤δ := by
      apply (div_le_iff₀ r0).mpr
      have q : A/δ≤‖x‖ := (le_max_right _ _).trans X.le
      linarith only [(div_le_iff₀ δ0).mp q]
    rw [mem_closedBall,dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg δ0.le).mpr
    intro i
    change ‖f x i-e i‖≤δ
    rw [Real.norm_eq_abs]
    exact (H x Xr (Sum.inl i)).1.trans Ab
  have GS (g : RestMetricMatrix→ℝ) (GG : ContDiffOn ℝ ∞ g restTimelikeCoefficientDomain) :
      actualOuterAllCartesianWeightedRates ((g∘actualOuterMetricFromTrueSlots)∘f) 0 actualOuterPureWeight :=
    actualOuter_same_native_smooth_compact_coefficient_has_pure_all_words f R FS FR
      (g∘actualOuterMetricFromTrueSlots) D K Dopen (isCompact_closedBall _ _) KD
      (GG.comp actualOuter_metric_from_true_slots_is_smooth.contDiffOn (fun _ X=>X)) fK
  constructor
  · intro i j
    exact GS _ (restTimelike_inverse_entry_smooth i j)
  · exact GS _ restTimelike_volume_smooth

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_metric_from_true_slots_is_smooth
#print axioms EMClassification.Tod4.actualOuter_same_critical_chart_inverse_and_density_all_native_pure_rates

