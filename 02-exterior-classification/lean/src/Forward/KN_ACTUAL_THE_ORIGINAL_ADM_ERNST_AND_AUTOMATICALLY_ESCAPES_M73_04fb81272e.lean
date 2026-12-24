import TOD2_FORWARD_KN_ACTUAL_THE_UNSCALED_ADM_HARMONIC_ERNST_SCALAR_IS_THE_ORIGINAL_PHYSICAL_KILLING_SQUARE_BOTH_REAL_POTENTIALS_AND_TWIST_ON_THE_SA_H8AF3E9D353_M73
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_ADM_ESTIMATE_ALONG_EVERY_MOVING_ANGULAR_RAY_AUTOMATICALLY_CONTROLS_ALL_POINTS_OF_THE_UNSCALED_FAR_TAIL_WITH_ONE_COMMON_RADIUS_M72
import integration_tod3.RecoveryActualRoundOneOriginalEnd
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric RestHarmonic Tod4
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def knActualReducedErnstValueAt (z:ℂ):ℂ:=
  knActualOriginalReducedSecondPotential (fun _=>z) 0

def knActualPhysicalOriginalRadialPotential
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (q:OrbitSpace H.flow H.outside):ℝ:=
  -(knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D (D.product (0,q)).val)).re

theorem kn_actual_the_actual_marked_ernst_is_constant_along_the_very_same_original_Killing_flow
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (x:M) (hx:x∈H.outside) (t:ℝ):
    knActualRawPhysicalMarkedErnst H D (H.flow.eval t x)=knActualRawPhysicalMarkedErnst H D x:=by
  have g:=kn_actual_the_squared_stationary_norm_is_the_same_on_a_point_and_every_original_translated_representative H x t
  have em:=D.potentialsStationary x hx t
  have tw:=D.twistStationary x hx t
  dsimp only at g
  simp only [knActualRawPhysicalMarkedErnst,g,em.1,em.2,tw]

theorem kn_actual_the_same_real_second_potential_is_read_on_every_representative_of_the_original_orbit_without_any_boundedness_or_smoothness_of_the_section_clock
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ) (v:H.actualOutsideOpen):
    knActualPhysicalOriginalRadialPotential H D (H.actualOrbitProjection v)=
      -(knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D v.val)).re:=by
  let w:=D.product.symm v
  have h:D.product (w.1,w.2)=v:=D.product.apply_symm_apply v
  have orb:H.actualOrbitProjection v=w.2:=by rw [←h,D.orbit]
  have fl:v.val=H.flow.eval w.1 (D.product (0,w.2)).val:=h ▸ D.flow w.1 w.2
  rw [orb,fl,kn_actual_the_actual_marked_ernst_is_constant_along_the_very_same_original_Killing_flow H D _ (D.product (0,w.2)).property]
  rfl

theorem kn_actual_the_original_input_and_one_positive_true_ADM_mass_determine_an_actual_smooth_harmonic_outer_marking_on_which_the_physical_quotient_second_potential_escapes_uniformly
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ) (mp:0<D.sameADMMass):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    ∃R≥D.productRadius,∃e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel,
      e.target={y|R<‖y‖} ∧ ContMDiffOn CutModel CutModel ∞ e e.source ∧ ContMDiffOn CutModel CutModel ∞ e.symm e.target ∧
      ∀b:ℝ,∃n:ℕ,∀q∈actualWrittenOuterTail e.symm R n,b<knActualPhysicalOriginalRadialPotential H D q:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
  let C:=D.A.toPhysicalChart
  let q:=fun y:SpaceModel=> -(knActualOriginalReducedSecondPotential (C.ernst ψ) (restTimeWrittenSlice τ y)).re
  let s:=max D.cutRadius 0+1
  have sc:D.cutRadius<s:=(le_max_left ..).trans_lt (lt_add_one _)
  have s0:0<s:=(le_max_right ..).trans_lt (lt_add_one _)
  obtain ⟨R,Rp,e,tgt,es,ei,reg⟩:=kn_actual_one_genuine_harmonic_orbit_chart_identifies_the_original_zero_section_scalar_and_the_very_same_ADM_ernst_at_every_point_of_its_whole_marked_tail H τ D
  have tail:=kn_actual_the_genuine_unscaled_ADM_Ernst_potential_has_one_inverse_mass_bound_uniform_over_the_entire_marked_end_rather_than_separate_raywise_thresholds H τ D mp s sc s0
  have far:=kn_actual_a_positive_uniform_cartesian_radial_slope_makes_the_measured_physical_scalar_diverge_on_every_entire_truncated_tail q D.sameADMMass⁻¹ R (inv_pos.mpr mp) tail
  refine ⟨R,Rp,e,tgt,es,ei,?_⟩
  intro b
  obtain ⟨n,h⟩:=far b
  refine ⟨n,?_⟩
  rintro z ⟨y,hy,rfl⟩
  have yh:R+(n:ℝ)<‖y‖:=hy
  have yt:y∈e.target:=tgt.symm ▸ ((le_add_of_nonneg_right (Nat.cast_nonneg n)).trans_lt yh)
  have r:=reg y yt
  change b< -(knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D (D.product (0,e.symm y)).val)).re
  rw [←r]
  exact h y yh

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_real_second_potential_is_read_on_every_representative_of_the_original_orbit_without_any_boundedness_or_smoothness_of_the_section_clock
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_input_and_one_positive_true_ADM_mass_determine_an_actual_smooth_harmonic_outer_marking_on_which_the_physical_quotient_second_potential_escapes_uniformly
