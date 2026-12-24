import TOD2_FORWARD_KN_ACTUAL_EVERY_ORIENTED_REAL_SPACETIME_BOX_OF_THE_RAW_INPUT_READS_THE_ADM_NORMALIZED_ERNST_FUNCTION_UP_TO_THE_SAME_SQUARED_CLOCK_CONSTANT_M78
import TOD2_FORWARD_KN_ACTUAL_A_TRUE_FULL_RANK_STATIONARY_GAUSS_BOX_RECOVERS_SMOOTHNESS_OF_ITS_OWN_REAL_OR_COMPLEX_PHYSICAL_SCALAR_ON_THE_ORIGINAL_SPACETIME_M78
import TOD2_FORWARD_KN_ACTUAL_THE_NATIVE_ORIGINAL_ERNST_MOVING_GAUSS_ROOM_MAKES_THE_REAL_RADIAL_POTENTIAL_SMOOTH_ON_THE_PHYSICAL_MANIFOLD_WITHOUT_ANY_CAUSAL_GRADIENT_OR_BOUND_M78
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_ADM_ERNST_AND_SECOND_RADIAL_POTENTIAL_DESCEND_TO_THE_PHYSICAL_ORBIT_ON_EVERY_SECTION_AND_THEIR_OWN_HARMONIC_OUTER_TAIL_AUTOMATICALLY_ESCAPES_M73
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic StationaryRicci ChartCovariance StationaryTransform StationaryPrimitive KNConverse
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3900000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_true_original_ADM_marked_Ernst_itself_is_smooth_on_the_entire_DOC_before_any_model_recognition_from_the_one_original_input
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ):
    ContMDiffOn STModel 𝓘(ℝ,ℂ) ∞ (knActualRawPhysicalMarkedErnst H D) H.outside:=by
  intro x hx
  let p:H.outside:=⟨x,hx⟩
  obtain ⟨W,_,reg,_⟩:=kn_actual_the_same_original_input_produces_around_every_physical_point_one_full_rank_smooth_stationary_box_in_which_the_ADM_normalized_Ernst_scalar_is_the_true_local_Ernst_times_the_squared_clock_factor H D p
  exact (kn_actual_smoothness_of_a_scalar_in_one_actual_full_rank_stationary_box_is_smoothness_of_that_same_original_spacetime_scalar_at_the_marked_event H p W _ reg).contMDiffWithinAt

theorem kn_actual_the_true_ADM_radial_Ernst_potential_is_smooth_on_the_real_DOC_from_its_own_positive_orbit_values_without_any_spacetime_regularity_input
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (pp:∀q,0<knActualPhysicalOriginalRadialPotential H D q):
    ContMDiffOn STModel RModel ∞ (fun x=> -(knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D x)).re) H.outside:=by
  intro x hx
  let E:=knActualRawPhysicalMarkedErnst H D
  let u:ℂ→ℂ:=fun a=>(1-a)/2
  have re(y:ℂ):knActualReducedErnstValueAt y= -(1-u y)/u y:=by
    change -(sinAngle (Real.pi/2))*(1-u y)/chiAngle (u y) (Real.pi/2)=_
    rw [kn_sZero_actual_angle_uses_U,show sinAngle (Real.pi/2)=1 by simp [sinAngle],neg_one_mul]
  let p:H.actualOutsideOpen:=⟨x,hx⟩
  have pos:=pp (H.actualOrbitProjection p)
  rw [kn_actual_the_same_real_second_potential_is_read_on_every_representative_of_the_original_orbit_without_any_boundedness_or_smoothness_of_the_section_clock H D p] at pos
  have nz:u (E x)≠0:=by
    intro z
    change 0< -(knActualReducedErnstValueAt (E x)).re at pos
    rw [re,z,div_zero] at pos
    simp at pos
  have us:ContDiffAt ℝ ∞ u (E x):=by dsimp only [u];fun_prop
  have rr:ContDiffAt ℝ ∞ (fun y=> -(knActualReducedErnstValueAt y).re) (E x):=by
    have h:ContDiffAt ℝ ∞ (fun y=> -(1-u y)/u y) (E x):=by
      simp only [div_eq_mul_inv]
      exact (contDiffAt_const.sub us).neg.mul (kn_actual_smooth_inverse_of_a_complex_scalar_on_a_real_normed_space u (E x) ∞ us nz)
    have o:ContDiffAt ℝ ∞ (fun y=>knActualReducedErnstValueAt y) (E x):=h.congr_of_eventuallyEq (Eventually.of_forall re)
    exact (Complex.reCLM.contDiff.contDiffAt.comp _ o).neg
  have ec:ContMDiffAt STModel 𝓘(ℝ,ℂ) ∞ E x:=(kn_actual_the_true_original_ADM_marked_Ernst_itself_is_smooth_on_the_entire_DOC_before_any_model_recognition_from_the_one_original_input H D).contMDiffAt (H.actualOutside_isOpen.mem_nhds hx)
  exact ((contMDiffAt_iff_contDiffAt.mpr rr).comp x ec).contMDiffWithinAt

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_original_ADM_marked_Ernst_itself_is_smooth_on_the_entire_DOC_before_any_model_recognition_from_the_one_original_input
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_ADM_radial_Ernst_potential_is_smooth_on_the_real_DOC_from_its_own_positive_orbit_values_without_any_spacetime_regularity_input
