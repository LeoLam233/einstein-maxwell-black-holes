import TOD2_FORWARD_KN_ACTUAL_POSITIVE_RESCALE_OF_THE_ORIGINAL_KILLING_CLOCK_PRESERVES_THE_ENTIRE_CLASSIFICATION_INPUT_ITS_EXACT_DOMAIN_AND_EVERY_ORIGINAL_END_WITHOUT_CHANGING_THE_METRIC_OR_FIELD_M84
import TOD2_FORWARD_KN_ACTUAL_THE_PHYSICAL_HODGE_AND_THE_EXTERIOR_DERIVATIVE_OF_THE_GENUINE_KILLING_COVECTOR_HAVE_EXACT_LINEAR_CLOCK_WEIGHTS_IN_THE_ORIGINAL_ORIENTATION_M83
import integration_tod3.RestActualOriginalPhysicalEndReceipt
namespace EMClassification.Tod3.Recovery
open Set Function Filter Tod4 RestHarmonic
open scoped Topology Manifold Matrix BigOperators ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

omit [IsManifold STModel ∞ M] in
theorem kn_actual_a_single_physical_scalar_derivative_scales_in_its_actual_manifold_tangent_space
    (f:M→ℝ) (x:M) (a:TVec x→L[ℝ]ℝ) (hf:HasMFDerivAt STModel RModel f x a) (c:ℝ):
    HasMFDerivAt STModel RModel (fun z=>c*f z) x (c • a):=by
  let L:ℝ→L[ℝ]ℝ:=c • ContinuousLinearMap.id ℝ ℝ
  have rel:=L.hasFDerivAt.hasMFDerivAt.comp x hf
  exact rel

theorem kn_actual_the_retimed_original_Killing_field_and_its_actual_first_order_electric_and_magnetic_potentials_give_the_genuine_corrected_twist_two_form_one_power_of_the_same_clock
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (α:ℝ) (ap:0<α) (x:M):
    let H':=knActualInputAtPositiveMarkedStationaryClock H α ap
    let region:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α ap H.R
    let o':=knActualOrientationOnIdenticalOriginalRegion region D.orientation
    let a:=fun z=>α*D.electric z
    let b:=fun z=>α*D.magnetic z
    actualCorrectedTwistTwo H' o' a b x=α • actualCorrectedTwistTwo H D.orientation D.electric D.magnetic x:=by
  intro H' region o' a b
  let K:=actualExteriorOne (fun z=>H.g z (H.T z))
  have tr:actualExteriorOne (fun z=>H.g z (α • H.T z))=(fun z=>α • K z):=
    funext (kn_actual_retiming_the_true_stationary_field_retains_the_exact_linear_factor_in_the_genuine_spacetime_exterior_of_its_metric_covector H α)
  have hd:actualOrientedDual o' H'.g (actualExteriorOne (fun z=>H'.g z (H'.T z))) x=α • actualOrientedDual D.orientation H.g K x:=by
    change actualOrientedDual D.orientation H.g (actualExteriorOne (fun z=>H.g z (α • H.T z))) x=_
    rw [tr]
    exact kn_actual_the_true_spacetime_Hodge_commutes_with_constant_multiples_of_its_original_field_keeping_the_same_orientation_sign_in_every_original_chart D.orientation H.g K α x
  unfold actualCorrectedTwistTwo
  rw [hd]
  ext u v
  change α*actualOrientedDual D.orientation H.g K x u v-2*((α*D.electric x)*actualOrientedDual D.orientation H.g H.F x u v-(α*D.magnetic x)*H.F x u v)=
    α*(actualOrientedDual D.orientation H.g K x u v-2*(D.electric x*actualOrientedDual D.orientation H.g H.F x u v-D.magnetic x*H.F x u v))
  ring

theorem kn_actual_one_retimed_original_input_and_one_marked_DOC_orientation_supply_both_physical_Maxwell_contractions_the_genuine_twist_contraction_and_all_three_stationary_potentials
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (α:ℝ) (ap:0<α):
    let H':=knActualInputAtPositiveMarkedStationaryClock H α ap
    let region:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α ap H.R
    let o':=knActualOrientationOnIdenticalOriginalRegion region D.orientation
    let a:=fun z=>α*D.electric z
    let b:=fun z=>α*D.magnetic z
    let ψ:=fun z=>α^2*D.twist z
    (∀x∈H'.outside,HasMFDerivAt STModel RModel a x (H'.F x (H'.T x))) ∧
    (∀x∈H'.outside,HasMFDerivAt STModel RModel b x (actualOrientedDual o' H'.g H'.F x (H'.T x))) ∧
    (∀x∈H'.outside,HasMFDerivAt STModel RModel ψ x (actualCorrectedTwistTwo H' o' a b x (H'.T x))) ∧
    ∀x∈H'.outside,∀t,a (H'.flow.eval t x)=a x ∧ b (H'.flow.eval t x)=b x ∧ ψ (H'.flow.eval t x)=ψ x:=by
  intro H' region o' a b ψ
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    change HasMFDerivAt STModel RModel a x (H.F x (α • H.T x))
    rw [map_smul]
    exact kn_actual_a_single_physical_scalar_derivative_scales_in_its_actual_manifold_tangent_space _ _ _ (D.dElectric x (region ▸ hx)) α
  · intro x hx
    change HasMFDerivAt STModel RModel b x (actualOrientedDual D.orientation H.g H.F x (α • H.T x))
    rw [map_smul]
    exact kn_actual_a_single_physical_scalar_derivative_scales_in_its_actual_manifold_tangent_space _ _ _ (D.dMagnetic x (region ▸ hx)) α
  · intro x hx
    have cor:actualCorrectedTwistTwo H' o' a b x=α • actualCorrectedTwistTwo H D.orientation D.electric D.magnetic x:=
      kn_actual_the_retimed_original_Killing_field_and_its_actual_first_order_electric_and_magnetic_potentials_give_the_genuine_corrected_twist_two_form_one_power_of_the_same_clock H D α ap x
    rw [cor]
    change HasMFDerivAt STModel RModel ψ x (α • ((actualCorrectedTwistTwo H D.orientation D.electric D.magnetic x) (α • H.T x)))
    rw [map_smul,smul_smul,←sq]
    exact kn_actual_a_single_physical_scalar_derivative_scales_in_its_actual_manifold_tangent_space _ _ _ (D.dTwist x (region ▸ hx)) (α^2)
  · intro x hx t
    have h:=D.potentialsStationary x (region ▸ hx) (α*t)
    have k:=D.twistStationary x (region ▸ hx) (α*t)
    exact ⟨congrArg (fun r:ℝ=>α*r) h.1,congrArg (fun r:ℝ=>α*r) h.2,congrArg (fun r:ℝ=>α^2*r) k⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_retimed_original_input_and_one_marked_DOC_orientation_supply_both_physical_Maxwell_contractions_the_genuine_twist_contraction_and_all_three_stationary_potentials
