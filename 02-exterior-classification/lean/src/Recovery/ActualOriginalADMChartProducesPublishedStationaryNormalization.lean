import integration_tod3.RecoveryActualADMTimeScaleIsUniquePublishedStationaryNormalization
import integration_tod3.RecoveryActualOriginalMarkedHarmonicReceiptAndSmallShear

/-! Existence as well as uniqueness of the actual normalization is
produced from the original H. Quantitative rate on every original
selected-end sphere; no MP or KN identification assumed. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function StationaryRicci ChartCovariance Tod4 RestHarmonic RestNewton SpinClifford
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_recovery_original_ADM_chart_produces_normalizesAtEnd_on_all_raw_spheres
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (p : NNReal) (p1 : p<1) (lip : LipschitzWith p (normOriginalRestHarmonicSpatialDisplacement D.u)) :
    NormalizesAtEnd H D.a⁻¹ := by
  let G := restMassActualHarmonicSpatialForwardFromRaw D.m D.u
  let v := 1-(p:ℝ)
  let b := ‖normOriginalRestHarmonicSpatialDisplacement D.u 0‖
  let j : RestPhysicalComponent := Sum.inl (0,0)
  let price := D.critical.initialPrice j
  let w := D.A.toPhysicalChart.state τ j
  have v0 : 0<v := sub_pos.mpr (show (p:ℝ)<1 from p1)
  have init := D.critical.initial j
  refine ⟨inv_pos.mpr D.a0,?_⟩
  intro ε hε
  let U := max 1 (max D.productRadius (max (2*D.critical.radius) (price/ε)))
  refine ⟨max H.R ((U+b)/v),le_max_left _ _,?_⟩
  intro x hx
  have big : U+b<v*‖x‖ := by rw [mul_comm];exact (div_lt_iff₀ v0).mp ((le_max_right _ _).trans_lt hx)
  have low := actual_recovery_solved_harmonic_forward_coercive_on_original_radius D.m D.u p p1 lip x
  change v*‖x‖-b≤‖G x‖ at low
  have uy : U<‖G x‖ := by linarith only [big,low]
  have oy : 1<‖G x‖ := (le_max_left _ _).trans_lt uy
  have py : D.productRadius<‖G x‖ := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt uy
  have Ry : 2*D.critical.radius<‖G x‖ :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt uy
  have eps : price/ε<‖G x‖ := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt uy
  have est := init.2.2.2.1 (G x) oy.le
  have q := (rest_actual_filled_tail_same_zeroth_first D.critical.radius D.critical.radius_pos w (G x) Ry).1
  change |restOuterFilledTail D.critical.radius w (G x)|≤price*‖G x‖^(-(1:ℝ)) at est
  rw [q,Real.rpow_neg_one] at est
  have eq := actual_recovery_true_harmonic_time_square_on_same_selected_raw_label H τ D (G x) py
  have raw := (rest_mass_actual_original_and_harmonic_spatial_maps_both_exact D.a D.a0 D.m D.u D.A.inverseChart D.left D.right τ).1 x
  change D.A.toPhysicalChart.metric (restTimeWrittenSlice τ (G x)) 0 0 = D.a⁻¹^2*H.normOriginalActualStationarySquare _ at eq
  rw [raw] at eq
  have read : w (G x)=D.a⁻¹^2*H.normOriginalActualStationarySquare x+1 := by
    change D.A.toPhysicalChart.metric (restTimeWrittenSlice τ (G x)) 0 0-originalRestFlatMetric 0 0=_
    rw [eq,(rest_actual_flat_time0_and_mixed 0).1,sub_neg_eq_add]
  have h : price/‖G x‖<ε := (div_lt_iff₀ (zero_lt_one.trans oy)).mpr (by rw [mul_comm ε];exact (div_lt_iff₀ hε).mp eps)
  simp only [map_smul,_root_.smul_apply,smul_eq_mul]
  change |D.a⁻¹*(D.a⁻¹*H.normOriginalActualStationarySquare x)+1|<ε
  rw [←mul_assoc,←pow_two,←read]
  exact est.trans_lt (by simpa only [div_eq_mul_inv] using h)

theorem actual_recovery_original_H_has_its_unique_admissible_stationary_scale
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) :
    ∃ D : RestActualOriginalPhysicalEndReceipt H τ,
      (∃p:NNReal,p<1 ∧ LipschitzWith p (normOriginalRestHarmonicSpatialDisplacement D.u)) ∧
      NormalizesAtEnd H D.a⁻¹ ∧ ∀ α:ℝ,NormalizesAtEnd H α ↔ α=D.a⁻¹ := by
  obtain ⟨D,⟨p,p1,lip⟩,_⟩ := actual_original_input_produces_one_ADM_twist_product_receipt_with_solved_small_shear H τ
  have N := actual_recovery_original_ADM_chart_produces_normalizesAtEnd_on_all_raw_spheres H τ D p p1 lip
  exact ⟨D,⟨p,p1,lip⟩,N,fun α=>⟨actual_recovery_published_positive_stationary_scale_is_original_harmonic_clock H τ D α,
    fun h=>h.symm ▸ N⟩⟩

#print axioms actual_recovery_original_ADM_chart_produces_normalizesAtEnd_on_all_raw_spheres
#print axioms actual_recovery_original_H_has_its_unique_admissible_stationary_scale
end
end EMClassification.Tod3.Recovery