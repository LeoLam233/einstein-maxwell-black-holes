import integration_tod3.RecoveryActualMatchingMPChartGivesNativeSameProductGram
import integration_tod3.RestActualOriginalReceiptErnst

/-! The positive stationary scale at original infinity is fixed by
the actual solved harmonic ADM chart. Compare the two norms on the
same selected raw labels, not at an unregistered MP infinity. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function StationaryRicci ChartCovariance Tod4 RestHarmonic MPCenters ConverseGlue SpinClifford
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_recovery_true_harmonic_time_square_on_same_selected_raw_label
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (y : SpaceModel) (hy : D.productRadius<‖y‖) :
    let z := restTimeWrittenSlice τ y
    let x := restMassActualRawSpatialInverseFromHarmonic D.a D.a0 D.m D.A.inverseChart τ y
    D.A.toPhysicalChart.metric z 0 0=D.a⁻¹^2*H.normOriginalActualStationarySquare x := by
  intro z x
  let f := D.A.inverseChart
  let J := (normOriginalRestActualFourFrame D.a D.a0 D.m).symm
  let Q : Cov2 := H.normRealTailWrittenTensor H.g
  have zz := D.simultaneousCut y hy
  have v : z∈D.V := zz.1
  have fd : DifferentiableAt ℝ f z :=
    ((D.A.inverseSmooth z v).contDiffAt (D.A.isOpen.mem_nhds v)).differentiableAt (by simp)
  have ct : fderiv ℝ f z (eAxis 0)=eAxis 0 := by
    apply PiLp.ext
    intro i
    rw [←ChartCovariance.actual_axis_jacobian f z fd]
    exact D.A.time z v i
  have raw : H.R<‖x‖ := by
    rw [show x=(normOriginalTailFrame.symm (J (f z))).2 from rest_mass_actual_same_spatial_inverse_reads_original_label D.a D.a0 D.m f τ y]
    exact zz.2.1
  have q : Q (J (f z)) 0 0=H.normOriginalActualStationarySquare x := by
    have h := H.norm_original_raw_stationary_true_pullback_matrix (J (f z)) raw
    exact congrArg (fun B:Matrix Ix4 Ix4 ℝ=>B 0 0) h
  have jd : fderiv ℝ (fun v=>J v) (f z)=J.toContinuousLinearMap := J.toContinuousLinearMap.hasFDerivAt.fderiv
  rw [D.A.physical_chart_is_literal.1,D.preMetric]
  change actualCoordinatePull f (actualCoordinatePull J Q) z 0 0=_
  rw [actual_coordinatePull_chartB f _ z fd 0 0,ct,chartB_axes,
      actual_coordinatePull_chartB J Q (f z) J.toContinuousLinearMap.differentiableAt 0 0,
      jd]
  change chartB Q (J (f z)) (J (eAxis 0)) (J (eAxis 0))=_
  rw [show J (eAxis 0)=D.a⁻¹ • eAxis 0 from norm_original_rest_four_coefficients_are_true_time_scale D.a D.a0 D.m]
  simp only [map_smul,_root_.smul_apply,smul_eq_mul,chartB_axes,q]
  ring

theorem actual_recovery_published_positive_stationary_scale_is_original_harmonic_clock
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (α : ℝ) (norm₀ : NormalizesAtEnd H α) : α=D.a⁻¹ := by
  let y := fun r:ℝ=>r • endUnitAxis (0:Ix3)
  let x := fun r:ℝ=>restMassActualRawSpatialInverseFromHarmonic D.a D.a0 D.m D.A.inverseChart τ (y r)
  let g := fun r:ℝ=>D.A.toPhysicalChart.metric (restTimeWrittenSlice τ (y r)) 0 0
  let w := fun r:ℝ=>H.normOriginalActualStationarySquare (x r)
  have rad (r : ℝ) (hr : 0≤r) : ‖y r‖=r := by
    rw [show y r=r • endUnitAxis (0:Ix3) from rfl,norm_smul,Real.norm_of_nonneg hr,actual_recovery_end_axis_norm,mul_one]
  have e := (rest_actual_original_critical_read_on_any_moving_sphere D.critical (.inl (0,0)) y
    ((eventually_ge_atTop (0:ℝ)).mono rad)).1
  have mass : Tendsto (fun r:ℝ=>r*(g r+1)) atTop (𝓝 (D.critical.coefficient (.inl (0,0)))) := by
    apply e.congr
    intro r
    change r*(g r-originalRestFlatMetric 0 0)=r*(g r+1)
    rw [(rest_actual_flat_time0_and_mixed 0).1]
    ring
  have gone := mass.mul (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have gone₀ : Tendsto (fun r:ℝ=>g r+1) atTop (𝓝 0) := by
    rw [mul_zero] at gone
    apply gone.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    change (t*(g t+1))*t⁻¹=g t+1
    field_simp
  have glim : Tendsto g atTop (𝓝 (-1)) := by
    have h := gone₀.sub_const 1
    simpa only [add_sub_cancel_right,zero_sub] using h
  have wlim : Tendsto (fun t=>α^2*w t) atTop (𝓝 (-1)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨B,_,val⟩ := norm₀.2 ε hε
    obtain ⟨U,far⟩ := rest_mass_actual_same_harmonic_inverse_raw_label_cofinal D.a D.a0 D.m D.u
      (fun i=>(D.uC i).continuous) D.A D.right B τ
    filter_upwards [eventually_gt_atTop (max U 0)] with t ht
    have t0 := (le_max_right U 0).trans ht.le
    have hy : U<‖y t‖ := by rw [rad t t0];exact (le_max_left U 0).trans_lt ht
    have hx : B<‖x t‖ := by
      change B<‖restMassActualRawSpatialInverseFromHarmonic _ _ _ _ _ _‖
      rw [rest_mass_actual_same_spatial_inverse_reads_original_label]
      exact far _ hy
    have vv := val (x t) hx
    simp only [map_smul,_root_.smul_apply,smul_eq_mul] at vv
    change |α*(α*w t)+1|<ε at vv
    rw [Real.dist_eq,sub_neg_eq_add]
    rwa [pow_two,mul_assoc]
  have tie : (fun t=>D.a⁻¹^2*(α^2*w t))=ᶠ[atTop](fun t=>α^2*g t) := by
    filter_upwards [eventually_gt_atTop (max D.productRadius 0)] with t ht
    have hy : D.productRadius<‖y t‖ := by rw [rad t ((le_max_right _ _).trans ht.le)];exact (le_max_left _ _).trans_lt ht
    have rr : g t=D.a⁻¹^2*w t := actual_recovery_true_harmonic_time_square_on_same_selected_raw_label H τ D (y t) hy
    rw [rr]
    ring
  have L := tendsto_nhds_unique (wlim.const_mul (D.a⁻¹^2)) ((glim.const_mul (α^2)).congr' tie.symm)
  have sq : α^2=D.a⁻¹^2 := by linarith only [L]
  have p : 0<D.a⁻¹ := inv_pos.mpr D.a0
  exact (Real.sqrt_sq norm₀.1.le).symm.trans ((congrArg Real.sqrt sq).trans (Real.sqrt_sq p.le))

#print axioms actual_recovery_true_harmonic_time_square_on_same_selected_raw_label
#print axioms actual_recovery_published_positive_stationary_scale_is_original_harmonic_clock
end
end EMClassification.Tod3.Recovery