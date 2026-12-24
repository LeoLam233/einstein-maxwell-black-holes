import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_ADM_ERNST_AND_SECOND_RADIAL_POTENTIAL_DESCEND_TO_THE_PHYSICAL_ORBIT_ON_EVERY_SECTION_AND_THEIR_OWN_HARMONIC_OUTER_TAIL_AUTOMATICALLY_ESCAPES_M73
import TOD2_FORWARD_KN_ACTUAL_ONE_PHYSICAL_HODGE_MARKED_ZERO_SPIN_COST_ON_THE_ORIGINAL_HORIZONTAL_SECTION_WITH_ITS_ADM_KILLING_CLOCK_AND_ACTUAL_COMPLEX_FIELDS_M88
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5850000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def knActualOriginalCoulombPotentialAt (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ}
    (D:RestActualOriginalPhysicalEndReceipt H τ) (x:M):ℂ:=⟨D.a⁻¹*D.electric x,D.a⁻¹*D.magnetic x⟩

def knActualOriginalChargeRatioAt (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ}
    (D:RestActualOriginalPhysicalEndReceipt H τ) (c:ℂ) (x:M):ℂ:=
  c*knActualOriginalCoulombPotentialAt H D x/((1-knActualRawPhysicalMarkedErnst H D x)/2)

theorem kn_actual_the_same_phased_original_charge_ratio_is_read_at_all_times_of_the_complete_original_orbit
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (c:ℂ) (x:M) (hx:x∈H.outside) (t:ℝ):
    knActualOriginalChargeRatioAt H D c (H.flow.eval t x)=knActualOriginalChargeRatioAt H D c x:=by
  have em:=D.potentialsStationary x hx t
  simp only [knActualOriginalChargeRatioAt,knActualOriginalCoulombPotentialAt,em.1,em.2,
    kn_actual_the_actual_marked_ernst_is_constant_along_the_very_same_original_Killing_flow H D x hx]

theorem kn_actual_the_same_phased_original_charge_ratio_at_any_event_is_its_zero_clock_value_over_the_actual_orbit
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (c:ℂ) (v:H.actualOutsideOpen):
    knActualOriginalChargeRatioAt H D c (D.product (0,H.actualOrbitProjection v)).val=knActualOriginalChargeRatioAt H D c v.val:=by
  let w:=D.product.symm v
  have hw:D.product (w.1,w.2)=v:=D.product.apply_symm_apply v
  have oq:H.actualOrbitProjection v=w.2:=by rw [←hw,D.orbit]
  have evt:v.val=H.flow.eval w.1 (D.product (0,w.2)).val:=hw ▸ D.flow w.1 w.2
  rw [oq,evt,kn_actual_the_same_phased_original_charge_ratio_is_read_at_all_times_of_the_complete_original_orbit H D c _ (D.product (0,w.2)).property]

theorem kn_actual_the_same_raw_time_normalized_electric_magnetic_pair_and_genuine_Ernst_are_registered_on_the_original_harmonic_tail_before_selecting_the_charge_phase
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ)
    (u:SpaceModel) (far:D.productRadius<‖u‖):
    let z:=restTimeWrittenSlice τ u
    let p:=restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart z
    let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    p∈H.outside ∧ D.A.toPhysicalChart.complexPotential z=knActualOriginalCoulombPotentialAt H D p ∧
      D.A.toPhysicalChart.ernst ψ z=knActualRawPhysicalMarkedErnst H D p:=by
  intro z p ψ
  let x:=restMassActualRawSpatialInverseFromHarmonic D.a D.a0 D.m D.A.inverseChart τ u
  let w:=normOriginalTailFrame.symm ((normOriginalRestActualFourFrame D.a D.a0 D.m).symm (D.A.inverseChart z))
  have ix:x=w.2:=rest_mass_actual_same_spatial_inverse_reads_original_label D.a D.a0 D.m D.A.inverseChart τ u
  have high:H.R<‖x‖:=ix.symm ▸ (D.simultaneousCut u far).2.1
  let k:H.FarLabel:=⟨x,high⟩
  let z₀:=H.selectedEnd.ι x
  have out:z₀∈H.outside:=by
    change H.selectedEnd.ι k.val∈H.outside
    rw [←H.actualTailCut_val k]
    exact (H.actualTailCut k).val.property
  have evt:p=H.flow.eval w.1 z₀:=by
    change H.flow.eval w.1 (H.selectedEnd.ι w.2)=H.flow.eval w.1 (H.selectedEnd.ι x)
    rw [ix]
  have em:=D.potentialsStationary z₀ out w.1
  have ele:D.electric p=D.electric z₀:=by rw [evt];exact em.1
  have mag:D.magnetic p=D.magnetic z₀:=by rw [evt];exact em.2
  have e:D.A.toPhysicalChart.electric z=D.a⁻¹*D.electric p:=by rw [D.A.physical_chart_is_literal.2.2.1,D.preElectric,ele];rfl
  have b:D.A.toPhysicalChart.magnetic z=D.a⁻¹*D.magnetic p:=by rw [D.A.physical_chart_is_literal.2.2.2.1,D.preMagnetic,mag];rfl
  have hk:k.val=w.2:=ix
  have ev:(D.product (0,H.actualTailQuotient k)).val=p:=(D.simultaneousCut u far).2.2.2 k hk
  refine ⟨ev ▸ (D.product (0,H.actualTailQuotient k)).property,?_,kn_actual_the_very_same_original_physical_ernst_scalar_is_read_by_the_original_harmonic_ADM_chart_at_its_true_spacetime_point_not_at_a_fictitious_unboosted_section H τ D u far⟩
  change (D.A.toPhysicalChart.electric z:ℂ)+Complex.I*(D.A.toPhysicalChart.magnetic z:ℂ)=_
  rw [e,b]
  apply Complex.ext <;> simp [knActualOriginalCoulombPotentialAt]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_raw_time_normalized_electric_magnetic_pair_and_genuine_Ernst_are_registered_on_the_original_harmonic_tail_before_selecting_the_charge_phase
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_phased_original_charge_ratio_at_any_event_is_its_zero_clock_value_over_the_actual_orbit
