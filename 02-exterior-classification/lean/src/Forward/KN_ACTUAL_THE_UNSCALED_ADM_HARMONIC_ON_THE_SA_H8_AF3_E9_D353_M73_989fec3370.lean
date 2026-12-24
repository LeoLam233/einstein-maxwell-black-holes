import integration_tod3.RecoveryActualADMTimeScaleIsUniquePublishedStationaryNormalization
import integration_tod3.RecoveryActualSelectedRawAngularClockAndHarmonicOrbitRegistration
import TOD2_FORWARD_KN_ACTUAL_AN_ORIGINAL_NULL_HORIZON_ORBIT_PRODUCES_A_TRUE_VANISHING_KILLING_NORM_SEQUENCE_ON_EVERY_PHYSICAL_SECTION_M48
import TOD2_FORWARD_KN_ACTUAL_EVERY_UNSCALED_ORIGINAL_PHYSICAL_ADM_ERNST_CHART_PAYS_THE_TRUE_RADIAL_SCALAR_SLOPE_ONE_OVER_MASS_AND_RETURNS_THE_PHYSICAL_FAR_POSITIVE_BRANCH_M55
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric RestHarmonic Tod4
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def knActualRawPhysicalMarkedErnst
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ) (x:M):ℂ:=
  ((-(D.a⁻¹^2*H.g x (H.T x) (H.T x))-(D.a⁻¹*D.electric x)^2-(D.a⁻¹*D.magnetic x)^2:ℝ):ℂ)+
    Complex.I*((D.a⁻¹^2*D.twist x:ℝ):ℂ)

theorem kn_actual_the_very_same_original_physical_ernst_scalar_is_read_by_the_original_harmonic_ADM_chart_at_its_true_spacetime_point_not_at_a_fictitious_unboosted_section
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ)
    (y:SpaceModel) (hy:D.productRadius<‖y‖):
    let z:=restTimeWrittenSlice τ y
    let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    let p:=restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart z
    D.A.toPhysicalChart.ernst ψ z=knActualRawPhysicalMarkedErnst H D p:=by
  intro z ψ p
  let x:=restMassActualRawSpatialInverseFromHarmonic D.a D.a0 D.m D.A.inverseChart τ y
  let w:=normOriginalTailFrame.symm ((normOriginalRestActualFourFrame D.a D.a0 D.m).symm (D.A.inverseChart z))
  have ix:x=w.2:=rest_mass_actual_same_spatial_inverse_reads_original_label D.a D.a0 D.m D.A.inverseChart τ y
  have far:H.R<‖x‖:=ix.symm ▸ (D.simultaneousCut y hy).2.1
  let k:H.FarLabel:=⟨x,far⟩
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
  have no:H.g p (H.T p) (H.T p)=H.normOriginalActualStationarySquare x:=by
    rw [evt]
    exact kn_actual_the_squared_stationary_norm_is_the_same_on_a_point_and_every_original_translated_representative H z₀ w.1
  have m:D.A.toPhysicalChart.metric z 0 0=D.a⁻¹^2*H.g p (H.T p) (H.T p):=by
    rw [no]
    exact actual_recovery_true_harmonic_time_square_on_same_selected_raw_label H τ D y hy
  have e:D.A.toPhysicalChart.electric z=D.a⁻¹*D.electric p:=by
    rw [D.A.physical_chart_is_literal.2.2.1,D.preElectric,ele]
    rfl
  have b:D.A.toPhysicalChart.magnetic z=D.a⁻¹*D.magnetic p:=by
    rw [D.A.physical_chart_is_literal.2.2.2.1,D.preMagnetic,mag]
    rfl
  change ((-D.A.toPhysicalChart.metric z 0 0-(D.A.toPhysicalChart.electric z)^2-(D.A.toPhysicalChart.magnetic z)^2:ℝ):ℂ)+Complex.I*(ψ z:ℂ)=_
  rw [m,e,b]
  rfl

theorem kn_actual_one_genuine_harmonic_orbit_chart_identifies_the_original_zero_section_scalar_and_the_very_same_ADM_ernst_at_every_point_of_its_whole_marked_tail
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    ∃R≥D.productRadius,∃e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel,
      e.target={y|R<‖y‖} ∧ ContMDiffOn CutModel CutModel ∞ e e.source ∧ ContMDiffOn CutModel CutModel ∞ e.symm e.target ∧
      ∀y∈e.target,D.A.toPhysicalChart.ernst ψ (restTimeWrittenSlice τ y)=knActualRawPhysicalMarkedErnst H D (D.product (0,e.symm y)).val:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro ψ
  obtain ⟨R,lb,e,t,es,ei,reg⟩:=rest_mass_actual_original_harmonic_B_has_smooth_cofinal_chart H τ D
  refine ⟨R,lb,e,t,es,ei,?_⟩
  intro y hy
  have v:R<‖y‖:=by rw [t] at hy;exact hy
  rw [reg y hy]
  exact kn_actual_the_very_same_original_physical_ernst_scalar_is_read_by_the_original_harmonic_ADM_chart_at_its_true_spacetime_point_not_at_a_fictitious_unboosted_section H τ D y (lb.trans_lt v)

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_very_same_original_physical_ernst_scalar_is_read_by_the_original_harmonic_ADM_chart_at_its_true_spacetime_point_not_at_a_fictitious_unboosted_section
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_genuine_harmonic_orbit_chart_identifies_the_original_zero_section_scalar_and_the_very_same_ADM_ernst_at_every_point_of_its_whole_marked_tail
