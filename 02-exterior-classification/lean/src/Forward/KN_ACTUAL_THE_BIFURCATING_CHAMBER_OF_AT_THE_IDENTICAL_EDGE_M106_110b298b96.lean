import TOD2_FORWARD_KN_ACTUAL_THE_SAME_RAW_BIFURCATING_CHAMBER_HAS_SMOOTH_UNCONTRACTED_FARADAY_AND_CORRECTED_COMPLEX_KILLING_FORMS_WITH_THE_TRUE_HODG_HA091FE557B_M104
import TOD2_FORWARD_KN_ACTUAL_CHANGING_ONLY_THE_ORIGINAL_KILLING_CLOCK_BY_ITS_POSITIVE_ADM_CONSTANT_SCALES_THE_LITERAL_FOUR_DIMENSIONAL_KOMAR_TWO_FOR_H1B81702546_M103
import TOD2_FORWARD_KN_ACTUAL_THE_CANONICALLY_RETIMED_PHYSICAL_INPUT_OWNS_ITS_TRUE_CHARGE_POTENTIALS_AND_CORRECTED_TWIST_WITH_THEIR_FIRST_AND_SECOND_ADM_CLOCK_WEIGHTS_M84
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic StationaryTransform ChartCovariance
open scoped Topology ContDiff Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
local notation "E" => SpaceTimeModel

theorem kn_actual_the_true_retiming_of_the_original_input_scales_the_written_uncontracted_corrected_real_Killing_form_on_the_whole_spacetime_with_no_exception_for_stationary_fixed_points
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (A:RestActualOriginalPhysicalEndReceipt H τ)
    (α:ℝ) (ap:0<α) (x:M):
    let H':=knActualInputAtPositiveMarkedStationaryClock H α ap
    let eqD:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α ap H.R
    let o':=knActualOrientationOnIdenticalOriginalRegion eqD A.orientation
    knActualPhysicalCorrectedRealTwo H' o' (fun z=>α*A.electric z) (fun z=>α*A.magnetic z) x=
      α • knActualPhysicalCorrectedRealTwo H A.orientation A.electric A.magnetic x:=by
  intro H' eqD o'
  have K:=kn_actual_the_exterior_derivative_of_the_genuine_Killing_covector_scales_by_the_original_positive_ADM_clock_on_the_whole_spacetime_without_using_an_outside_only_coordinate_or_a_boundary_clock H α ap x
  unfold knActualPhysicalCorrectedRealTwo
  change actualOriginalKillingTensor H' x-2 • ((α*A.electric x) • H.F x+
    (α*A.magnetic x) • actualOrientedDual A.orientation H.g H.F x)=_
  rw [K]
  ext v w
  change α*actualOriginalKillingTensor H x v w-2*((α*A.electric x)*H.F x v w+
    (α*A.magnetic x)*actualOrientedDual A.orientation H.g H.F x v w)=
    α*(actualOriginalKillingTensor H x v w-2*(A.electric x*H.F x v w+A.magnetic x*actualOrientedDual A.orientation H.g H.F x v w))
  ring

variable [MeasurableSpace M] [BorelSpace M]

theorem kn_actual_the_same_true_original_bifurcating_chamber_admits_smooth_representatives_of_every_uncontracted_electromagnetic_and_complex_Komar_slot_at_the_positive_original_ADM_generator_without_using_a_clock_across_the_face
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (A:RestActualOriginalPhysicalEndReceipt H τ)
    {p:M} (D:H.OriginalOneSideCornerJetBox p) (α:ℝ) (ap:0<α):
    let χ:=extChartAt STModel p
    let H':=knActualInputAtPositiveMarkedStationaryClock H α ap
    let eqD:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α ap H.R
    let o':=knActualOrientationOnIdenticalOriginalRegion eqD A.orientation
    let a:=fun z=>α*A.electric z
    let b:=fun z=>α*A.magnetic z
    ∃(side:Set M) (W:Set E) (ε:ℝ) (F Df L Li:Cov2),
      IsOpen side ∧ p∈closure side ∧ side⊆H'.outside ∧
      (∀ᶠ q in 𝓝 p,q∈side ↔ D.lip ((D.sameBoxOriginalWrittenToPhysical.symm q).1.1:SpaceModel)<
        (D.sameBoxOriginalWrittenToPhysical.symm q).1.2 ∧ q∈H.outside) ∧
      IsOpen W ∧ χ p∈W ∧ W⊆χ.target ∧ (ε=1 ∨ ε= -1) ∧
      (∀i j,ContDiffOn ℝ ∞ (fun z=>F z i j) W ∧ ContDiffOn ℝ ∞ (fun z=>Df z i j) W ∧
        ContDiffOn ℝ ∞ (fun z=>L z i j) W ∧ ContDiffOn ℝ ∞ (fun z=>Li z i j) W) ∧
      (∀ z∈W∩χ.symm ⁻¹' side,o'.sign p z=ε ∧ F z=coordTensor H'.F p z ∧
        Df z=coordTensor (actualOrientedDual o' H'.g H'.F) p z ∧
        L z=coordTensor (knActualPhysicalCorrectedRealTwo H' o' a b) p z ∧
        Li z=coordTensor (actualCorrectedTwistTwo H' o' a b) p z):=by
  intro χ H' eqD o' a b
  obtain ⟨side,W,ε,u,v,t,F,Df,L,Li,os,ps,sub,tag,oW,pW,ss,sgn,_,_,_,sm,eqs,_⟩:=
    kn_actual_the_genuine_original_bifurcation_chamber_produces_smooth_representatives_of_the_true_uncontracted_Faraday_and_both_corrected_Killing_tensors_on_the_same_physical_side_without_a_stationary_clock_or_face_values H A D
  have sub':side⊆H'.outside:=by rwa [eqD]
  have R:knActualPhysicalCorrectedRealTwo H' o' a b=(fun x=>α • knActualPhysicalCorrectedRealTwo H A.orientation A.electric A.magnetic x):=
    funext (kn_actual_the_true_retiming_of_the_original_input_scales_the_written_uncontracted_corrected_real_Killing_form_on_the_whole_spacetime_with_no_exception_for_stationary_fixed_points H A α ap)
  have I:actualCorrectedTwistTwo H' o' a b=(fun x=>α • actualCorrectedTwistTwo H A.orientation A.electric A.magnetic x):=
    funext (kn_actual_the_retimed_original_Killing_field_and_its_actual_first_order_electric_and_magnetic_potentials_give_the_genuine_corrected_twist_two_form_one_power_of_the_same_clock H A α ap)
  refine ⟨side,W,ε,F,Df,(fun z i j=>α*L z i j),(fun z i j=>α*Li z i j),os,ps,sub',tag,oW,pW,ss,sgn,?_,?_⟩
  · intro i j
    obtain ⟨sf,sd,sl,si⟩:=sm i j
    exact ⟨sf,sd,contDiffOn_const.mul sl,contDiffOn_const.mul si⟩
  · intro z hz
    obtain ⟨_,_,_,mark,ef,ed,el,ei⟩:=eqs z hz
    refine ⟨mark,ef,ed,?_,?_⟩
    · funext i j
      change α*L z i j=_
      rw [R,el]
      rfl
    · funext i j
      change α*Li z i j=_
      rw [I,ei]
      rfl
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_retiming_of_the_original_input_scales_the_written_uncontracted_corrected_real_Killing_form_on_the_whole_spacetime_with_no_exception_for_stationary_fixed_points
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_true_original_bifurcating_chamber_admits_smooth_representatives_of_every_uncontracted_electromagnetic_and_complex_Komar_slot_at_the_positive_original_ADM_generator_without_using_a_clock_across_the_face
