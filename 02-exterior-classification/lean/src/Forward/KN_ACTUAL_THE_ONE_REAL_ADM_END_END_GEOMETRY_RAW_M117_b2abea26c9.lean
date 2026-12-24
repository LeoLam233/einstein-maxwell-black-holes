import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_ADM_ERNST_AND_SECOND_RADIAL_POTENTIAL_DESCEND_TO_THE_PHYSICAL_ORBIT_ON_EVERY_SECTION_AND_THEIR_OWN_HARMONIC_OUTER_TAIL_AUTOMATICALLY_ESCAPES_M73
import integration_tod3.RecoveryActualOuterChordEstimate
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryTransform
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem kn_actual_the_same_physical_ADM_end_itself_contains_orbits_of_arbitrarily_large_positive_signed_Ernst_potential_long_before_any_choice_of_horizontal_slice_spin_bundle_or_inner_cylinder
    {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ) (hm:0<D.sameADMMass):
    ∀b:ℝ,∃q,b<knActualPhysicalOriginalRadialPotential H D q:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  obtain ⟨R,_,e,_,_,_,tail⟩:=kn_actual_the_original_input_and_one_positive_true_ADM_mass_determine_an_actual_smooth_harmonic_outer_marking_on_which_the_physical_quotient_second_potential_escapes_uniformly H τ D hm
  intro b
  obtain ⟨n,h⟩:=tail b
  let t:=max (R+(n:ℝ)) 0+1
  have tp:0<t:=by unfold t;linarith only [le_max_right (R+(n:ℝ)) 0]
  have ht:R+(n:ℝ)<t:=(le_max_left _ _).trans_lt (lt_add_one _)
  let y:SpaceModel:=t • endUnitAxis 0
  have ny:‖y‖=t:=by rw [show y=t • endUnitAxis 0 from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos tp,actual_recovery_end_axis_norm,mul_one]
  exact ⟨e.symm y,h _ ⟨y,show R+(n:ℝ)<‖y‖ from ny.symm ▸ ht,rfl⟩⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_physical_ADM_end_itself_contains_orbits_of_arbitrarily_large_positive_signed_Ernst_potential_long_before_any_choice_of_horizontal_slice_spin_bundle_or_inner_cylinder
