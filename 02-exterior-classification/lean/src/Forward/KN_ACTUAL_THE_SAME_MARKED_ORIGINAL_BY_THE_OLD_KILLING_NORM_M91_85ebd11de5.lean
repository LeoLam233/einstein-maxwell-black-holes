import TOD2_FORWARD_KN_ACTUAL_THE_LITERAL_FIRST_ROTATED_POTENTIAL_HAS_ZERO_FOUR_DIMENSIONAL_DERIVATIVE_AND_VANISHING_FIRST_COMPLEX_FIELD_THROUGHOUT_EACH_TRUE_BOX_FROM_ITS_OWN_SECTION_SPIN_COST_M90
import TOD2_FORWARD_KN_ACTUAL_THE_PHASED_COMPLEX_POTENTIAL_AND_ITS_RATIO_ON_THE_TRUE_ORIGINAL_SECTION_ARE_INDEPENDENT_OF_THE_KILLING_CLOCK_AND_ARE_READ_BY_THE_SAME_REAL_ADM_HARMONIC_TAIL_FIELDS_M89
import integration_tod3.RecoveryActualSZeroStationaryInverse
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5850000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_original_dyonic_Faraday_and_its_physical_Hodge_in_every_genuine_ray_and_axis_box_are_the_rank_inverse_of_the_measured_second_complex_field_with_their_same_physical_charge_and_vanish_together_at_zero_charge
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ) (θ:ℝ) (β:ℝ):
    let α:=D.a⁻¹
    let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
    let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
    let o:=knActualOrientationOnIdenticalOriginalRegion reg D.orientation
    let c:=Complex.mk (Real.cos θ) (Real.sin θ)
    let E₀:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
    (∀x∈H.outside,0<1+H.g x (α • H.T x) (α • H.T x)) →
    (∀x∈H.outside,c*knActualOriginalCoulombPotentialAt H D x=(β:ℂ)*((1-knActualRawPhysicalMarkedErnst H D x)/2)) →
    ∀(p:H'.outside) (P:ActualAffinePhysicalBox H' p),
    (∀z∈P.dom,0<o.sign p.val (P.coordinates z)*(actualChartJacobian P.coordinates z).det) →
    knActualMarkedBoxReadsItsOwnPhysicalSpinCost H D θ P →
    let s:=fun z:E=>(P.read z).val
    let U:=originalU (knActualRawPhysicalMarkedErnst H D ∘ s)
    let w:=fun _:ℝ=>actualRecoveryNativeGaugeFromOldMetric P.metric (registeredAngleD U (Real.pi/2))
    let h:=P.originalCorrected (fun x=>α*D.electric x) (fun x=>α*D.magnetic x)
    let B:=registeredAngleSecond U h w (Real.pi/2)
    let F:=actualRecoveryNativeOriginalComplexTensor s E₀ (actualOrientedDual D.orientation H.g E₀)
    ∀z∈P.dom,F z=scaleForm ((β:ℂ)*(U z/star (U z))) (realFrameComplexPull (actualRankB stationTime (w (Real.pi/2) z)) (B z)) ∧
      (β=0→F z=0):=by
  intro α H' reg o c E₀ gap marked p P proper measured s U w h B F z hz
  let Er:=knActualRawPhysicalMarkedErnst H D∘s
  let Φ:=fun t=>c*P.originalPhi (fun x=>α*D.electric x) (fun x=>α*D.magnetic x) t
  obtain ⟨_,box⟩:=kn_actual_every_given_oriented_ADM_source_box_owns_the_literal_original_rank_transform_equations_for_its_actual_phased_Faraday_Hodge_and_registered_gravitational_potential H D θ p P proper
  have safe(t:E) (ht:t∈P.dom):0<1+P.metric t 0 0:=by
    rw [kn_actual_every_true_affine_stationary_box_reads_the_exact_original_stationary_norm_as_its_time_time_entry H' P t ht]
    exact gap (s t) (reg ▸ (P.read t).property)
  obtain ⟨zero,non,_⟩:=kn_actual_one_source_spin_measurement_on_the_true_horizontal_section_forces_the_entire_complex_first_transformed_field_and_the_full_original_charge_to_Ernst_ratio_differential_to_vanish_on_its_whole_four_dimensional_room P.dom P.metric Er Φ F h box safe 1 (Or.inl rfl) measured z hz
  have relation:Φ z=(β:ℂ)*U z:=marked (s z) (reg ▸ (P.read z).property)
  have hn:(∑i,stationTime i*w (Real.pi/2) z i)=1-registeredAngleD U (Real.pi/2) z:=by simp [stationTime,w,actualRecoveryNativeGaugeFromOldMetric]
  have out:=actual_sZero_stationary_old_Maxwell_inverse U Φ F h w z (β:ℂ) non relation hn zero
  refine ⟨out,?_⟩
  intro no
  rw [out,no]
  funext i j
  simp [scaleForm]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_dyonic_Faraday_and_its_physical_Hodge_in_every_genuine_ray_and_axis_box_are_the_rank_inverse_of_the_measured_second_complex_field_with_their_same_physical_charge_and_vanish_together_at_zero_charge
