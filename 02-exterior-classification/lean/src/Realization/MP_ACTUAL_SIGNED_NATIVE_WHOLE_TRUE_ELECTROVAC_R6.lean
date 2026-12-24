import TOD2_REALIZATION_MP_ACTUAL_POSITIVE_Q_READS_ORIGINAL_PHYSICAL_ELECTROVAC_R8
import TOD2_REALIZATION_MP_ACTUAL_SIGNED_CHART_TWO_FIELDS_SMOOTH_R6
import TOD2_REALIZATION_ACTUAL_PHYSICAL_EQUIVALENT_REGULAR_SOURCE_CHART
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_NONPOLAR_DENSE_ALL_RADIAL_CARRIERS
import TOD2_REALIZATION_ACTUAL_PHYSICAL_ELECTROVAC_EXTENDS_FROM_NATIVE_DENSE_SET_R5
import TOD2_REALIZATION_KN_ACTUAL_Q_NATIVE_DIFFERENTIAL_BIJECTIVE_R3

/-! Extend the same original MP fields on the genuine signed
product, including r=0 and the two physical polar axes. The
geometric signature supplied here will be obtained from the
same physical cutoff observer in the separate cone module. -/
namespace EMClassification.MPCenters
open Set Function Filter TopologicalSpace Matrix KNConverse ConverseGlue
open scoped ContDiff Manifold Topology Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem mp_actual_signed_native_q_rows_match_same_physical_tangent_columns
    (P:MPCenters k) (i:Fin k) (ε:ℝ) (U:Opens ℝ) :
    let X:=KNTrueOpenProduct U
    let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    ∀(z:knActualNativeQRoom U) (a b:Ix4),
      let f:=knActualNativeQProductMap U
      let u:=mfderiv STModel STModel f z (eAxis a)
      let v:=mfderiv STModel STModel f z (eAxis b)
      mpActualSignedProductMetric U P i ε (f z) u v=P.mpActualSignedQMetric i ε z.val a b∧
      mpActualSignedProductFaraday U P i ε (f z) u v=P.mpActualSignedQFaraday i ε z.val a b := by
  intro X
  let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  change ∀(z:knActualNativeQRoom U) (a b:Ix4),_
  intro z a b f u v
  have ⟨G,F⟩:=mp_actual_signed_product_two_fields_are_same_true_tangent_words U P i ε (f z) u v
  have read := kn_actual_native_Q_product_differential_has_its_own_true_five_slots U z
  have R (k:Ix4) : knActualNativeOpenVelocity U (f z)
      (mfderiv STModel STModel f z (eAxis k))=mpActualSignedQColumn z.val (eAxis k) :=
    read (eAxis k)
  rw [R a,R b] at G F
  exact ⟨G.trans (P.mp_actual_signed_Q_metric_reads_same_native_tangent_rows i ε z.val a b z.property.2),F⟩

theorem mp_actual_signed_whole_native_product_is_same_physical_electrovac
    (P:MPCenters k) (i:Fin k) (ε ρ:ℝ) (eps:ε^2=1) (ρ0:0<ρ)
    (H:∀r:ℝ,∀n:KNUnitDirection,|r|<ρ→
      (∀j:Fin k,j≠i→P.actualMPBlowupPosition i r n.val≠P.center j) ∧
      0<P.mpSignedCollarDenominator i (r,n.val)) :
    let U:=knSignedOpenRadial (-ρ) ρ
    let X:=KNTrueOpenProduct U
    let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let g:=mpActualSignedProductMetric U P i ε
    let F:=mpActualSignedProductFaraday U P i ε
    LorentzSignature g→SmoothTwoTensor g∧SmoothTwoTensor F∧PhysicalEquations g F := by
  intro U X
  let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
  let _ : IsManifold (modelWithCornersSelf ℝ KNFourProductModel) ∞ X:=kn_actual_original_carrier_smooth U
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : IsManifold STModel ∞ X:=actual_linear_receiving_atlas_has_same_smooth_transition knProductToPublishedModel
  let g:=mpActualSignedProductMetric U P i ε
  let F:=mpActualSignedProductFaraday U P i ε
  change LorentzSignature g→SmoothTwoTensor g∧SmoothTwoTensor F∧PhysicalEquations g F
  intro L
  obtain ⟨gS,FS⟩:=P.mp_actual_signed_same_true_product_fields_smooth i ε U
    (kn_actual_open_product_observations_smooth_in_same_atlas U)
    (fun r n=>let b:=H r.val n (abs_lt.mpr r.property);⟨b.2.ne',b.1⟩)
  refine ⟨gS,FS,?_⟩
  let D:=knActualNativeQRoom U
  let f:=knActualNativeQProductMap U
  let g₀:=P.mpActualSignedQMetric i ε
  let F₀:=P.mpActualSignedQFaraday i ε
  have flags (z:E) (Z:z∈(D:Set E)) :
      P.mpSignedCollarDenominator i (mpActualSignedQPoint z)≠0 ∧
        (∀j:Fin k,j≠i→P.actualMPBlowupPosition i (mpActualSignedQPoint z).1
          (mpActualSignedQPoint z).2≠P.center j) := by
    let n:KNUnitDirection:=⟨(mpActualSignedQPoint z).2,
      (kn_original_positive_latitude_radius_and_unit (axisRead 2 z) (axisRead 3 z) Z.2).2.2⟩
    have q := H (axisRead 1 z) n (abs_lt.mpr Z.1)
    exact ⟨q.2.ne',q.1⟩
  have A (z:E) (Z:z∈(D:Set E)) :=
    P.mp_actual_signed_Q_metric_and_Faraday_full_coordinate_analytic i ε z Z.2 (flags z Z).1 (flags z Z).2
  have Gs (a b:Ix4) : ContDiffOn ℝ ∞ (fun z=>g₀ z a b) (D:Set E):=
    fun z Z=>((A z Z).1 a b).contDiffAt.contDiffWithinAt
  have Fs (a b:Ix4) : ContDiffOn ℝ ∞ (fun z=>F₀ z a b) (D:Set E):=
    fun z Z=>((A z Z).2 a b).contDiffAt.contDiffWithinAt
  have symm (z:E) : (g₀ z).transpose=g₀ z := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  have Det (z:E) (Z:z∈(D:Set E)) : (g₀ z).det<0 := by
    change (P.mpActualSignedQMetric i ε z).det<0
    rw [P.mp_actual_signed_Q_metric_true_determinant i ε eps z Z.2 (flags z Z).1]
    exact neg_lt_zero.mpr (sq_pos_of_ne_zero (pow_ne_zero _ (flags z Z).1))
  have E₀ : ∀z∈(D:Set E),EinsteinMaxwellAt g₀ F₀ z :=
    P.mp_actual_signed_Q_true_equations_continue_from_same_positive_exterior i ε ρ eps ρ0 H
      (P.mp_actual_positive_q_same_original_Cartesian_both_fields_and_equations i ε ρ eps H).2.2
  apply converse_actual_physical_electrovac_extends_from_native_dense g F gS FS L
    {x:X | |x.2.2.val 2|<1} (kn_actual_native_nonpolar_is_dense_at_every_true_radius U)
  intro p y Y N
  obtain ⟨z,hz⟩:=kn_actual_native_Q_reaches_every_original_nonpolar_stationary_point U ((extChartAt STModel p).symm y) N
  exact actual_physical_equations_in_any_chart_from_same_regular_parametrized_source D f
    (kn_actual_Q_into_true_native_atlas_is_smooth U) (kn_actual_native_Q_product_differential_is_bijective U)
    g F g₀ F₀ (P.mp_actual_signed_native_q_rows_match_same_physical_tangent_columns i ε U)
    Gs Fs symm (fun z _=>P.mp_actual_signed_Q_Faraday_is_alternating i ε z) Det E₀ p y Y z hz

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_signed_native_q_rows_match_same_physical_tangent_columns
#print axioms EMClassification.MPCenters.mp_actual_signed_whole_native_product_is_same_physical_electrovac
