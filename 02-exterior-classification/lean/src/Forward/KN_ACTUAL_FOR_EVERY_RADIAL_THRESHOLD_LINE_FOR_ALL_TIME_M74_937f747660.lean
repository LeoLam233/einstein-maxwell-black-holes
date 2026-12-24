import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_ADM_ERNST_AND_SECOND_RADIAL_POTENTIAL_DESCEND_TO_THE_PHYSICAL_ORBIT_ON_EVERY_SECTION_AND_THEIR_OWN_HARMONIC_OUTER_TAIL_AUTOMATICALLY_ESCAPES_M73
import TOD6_HORIZON_GENERATOR_ACTUAL_FIXED_LINE_BARRIER_COMMUNICATION
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric RestHarmonic Tod4
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_each_scalar_barrier_threshold_admits_one_genuine_remote_original_Killing_line_above_it_at_all_real_times_communicating_in_both_directions_with_every_original_DOC_event
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ)
    (mp:0<D.sameADMMass) (b:ℝ):
    let P:=fun z:M=> -(knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D z)).re
    ∃u:SpaceModel,H.R<‖u‖ ∧ (∀t:ℝ,b<P (H.flow.eval t (H.selectedEnd.ι u))) ∧
      ∀x∈H.outside,(∃a,Chronological H.g H.timeDirection (H.flow.eval a (H.selectedEnd.ι u)) x) ∧
        ∃a,Chronological H.g H.timeDirection x (H.flow.eval a (H.selectedEnd.ι u)):=by
  intro P
  let C:=D.A.toPhysicalChart
  let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
  let q:=fun y:SpaceModel=> -(knActualOriginalReducedSecondPotential (C.ernst ψ) (restTimeWrittenSlice τ y)).re
  let s:=max D.cutRadius 0+1
  have sc:D.cutRadius<s:=(le_max_left ..).trans_lt (lt_add_one _)
  have s0:0<s:=(le_max_right ..).trans_lt (lt_add_one _)
  have tail:=kn_actual_the_genuine_unscaled_ADM_Ernst_potential_has_one_inverse_mass_bound_uniform_over_the_entire_marked_end_rather_than_separate_raywise_thresholds H τ D mp s sc s0
  obtain ⟨n,hi⟩:=kn_actual_a_positive_uniform_cartesian_radial_slope_makes_the_measured_physical_scalar_diverge_on_every_entire_truncated_tail q D.sameADMMass⁻¹ D.productRadius (inv_pos.mpr mp) tail b
  obtain ⟨y,hy⟩:=NormedSpace.exists_lt_norm ℝ SpaceModel (D.productRadius+(n:ℝ))
  have yf:D.productRadius<‖y‖:=(le_add_of_nonneg_right (Nat.cast_nonneg n)).trans_lt hy
  let z:=restTimeWrittenSlice τ y
  let w:=normOriginalTailFrame.symm ((normOriginalRestActualFourFrame D.a D.a0 D.m).symm (D.A.inverseChart z))
  let u:=restMassActualRawSpatialInverseFromHarmonic D.a D.a0 D.m D.A.inverseChart τ y
  have uv:u=w.2:=rest_mass_actual_same_spatial_inverse_reads_original_label D.a D.a0 D.m D.A.inverseChart τ y
  have rf:H.R<‖u‖:=uv.symm ▸ (D.simultaneousCut y yf).2.1
  let v:=restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart z
  have ev:v=H.flow.eval w.1 (H.selectedEnd.ι u):=by
    change H.flow.eval w.1 (H.selectedEnd.ι w.2)=H.flow.eval w.1 (H.selectedEnd.ι u)
    rw [uv]
  let k:H.FarLabel:=⟨u,rf⟩
  have outside:H.selectedEnd.ι u∈H.outside:=(H.actualTailCut_val k) ▸ (H.actualTailCut k).val.property
  have read:=kn_actual_the_very_same_original_physical_ernst_scalar_is_read_by_the_original_harmonic_ADM_chart_at_its_true_spacetime_point_not_at_a_fictitious_unboosted_section H τ D y yf
  have val:q y=P v:=by
    change -(knActualReducedErnstValueAt (C.ernst ψ z)).re= -(knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D v)).re
    rw [read]
  have inv(t:ℝ):P (H.flow.eval t (H.selectedEnd.ι u))=P (H.selectedEnd.ι u):=by
    unfold P
    rw [kn_actual_the_actual_marked_ernst_is_constant_along_the_very_same_original_Killing_flow H D _ outside]
  obtain ⟨_,_,_,comm⟩:=H.horizon_actual_fixed_line_barrier_and_communication u rf
  refine ⟨u,rf,?_,comm⟩
  intro t
  have pay:b<P v:=val ▸ hi y hy
  rw [ev,inv] at pay
  rwa [inv]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_each_scalar_barrier_threshold_admits_one_genuine_remote_original_Killing_line_above_it_at_all_real_times_communicating_in_both_directions_with_every_original_DOC_event
