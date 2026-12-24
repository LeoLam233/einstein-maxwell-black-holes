import TOD2_FORWARD_KN_ACTUAL_THE_TWO_TRUE_PROJECTIVE_MAXWELL_FIELDS_AND_THEIR_PAIRED_ELECTRIC_AND_CURVATURE_CURRENTS_ARE_ALTERNATING_ON_EVERY_ORIGIN_H2A4F2D6B67_M106
import TOD2_FORWARD_KN_ACTUAL_THE_HODGE_VECTOR_OF_THE_RESTRICTION_OF_ANY_REAL_SPACETIME_TWO_FORM_TO_THE_TRUE_GLOBAL_SECTION_IS_ONE_PHYSICAL_ATLAS_DIV_HE19318A2DE_M96
import TOD2_FORWARD_KN_ACTUAL_RAISING_THE_ORIGINAL_STATIONARY_COVECTOR_AND_CONTRACTING_THE_REAL_HORIZONTAL_CURVATURE_ON_THE_SAME_SECTION_GIVES_ONE_IN_H3A111CA9C7_M98
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SwitchedFlux StationaryTransform ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_on_one_genuine_physical_section_the_original_Komar_orientation_and_the_same_actual_projective_Maxwell_forms_supply_both_global_native_Dirac_currents_and_both_written_divergences_with_no_independent_orientation_or_vector_field
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (θ:ℝ)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (written:∀p,ContMDiffOn NativeSpaceModel STModel ∞ (fun y=>(σ ((C.chart p).symm y)).val) (C.chart p).target)
    (rank:∀p y,y∈(C.chart p).target→
      let s:=fun z=>(σ ((C.chart p).symm z)).val
      (restMassActualNativeSectionAmbientFrame H s (s y) y).det≠0)
    (overlap:∀p q,ContDiffOn ℝ ∞ (C.transition p q) (C.spinOverlap p q))
    (sym:∀p y,y∈(C.chart p).target→(C.metric p y).transpose=C.metric p y):
    let P:RestActualNativeSection C H.outside:=⟨fun z=>(σ z).val,fun z _=>(σ z).property,written⟩
    let o:=P.originalCorrectedKomarBook (H:=H) D.orientation D.electric D.magnetic D.dElectric D.dMagnetic rank
    let R:=knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H D σ θ
    let Ω:MetricField M:=fun z=>(R z).1
    let B:MetricField M:=fun z=>(R z).2
    let G:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let b:((z:M)→TVec z→L[ℝ]ℝ):=fun z=>G z (D.a⁻¹ • H.T z)
    (∀p i j,ContDiffOn ℝ ∞ (fun z=>P.nativeForm B p z i j) (C.chart p).target) →
    (∀p i j,ContDiffOn ℝ ∞ (fun z=>P.nativeForm Ω p z i j) (C.chart p).target) →
    (∀p i,ContDiffOn ℝ ∞ (fun z=>knActualNativeSectionOneForm P b p z i) (C.chart p).target) →
    ∃E Z:RestActualSpatialDivergenceField C,
      E.vector=knActualHodgeVectorOfTheRealSectionRestriction P o B ∧
      Z.vector=knActualPhysicalRaisedSectionCurvatureOnShift P Ω b ∧
      (∀p,E.divergence p=restActualWrittenVectorDivergence C E.vector p (C.chart p p)) ∧
      ∀p,Z.divergence p=restActualWrittenVectorDivergence C Z.vector p (C.chart p p):=by
  intro P o R Ω B G b sB sΩ sb
  have alt:∀z∈H.outside,∀v w:TVec z,B z v w= -B z w v:=fun z _ v w=>
    (kn_actual_the_genuine_retained_Faraday_and_Komar_inputs_force_full_spacetime_antisymmetry_of_both_transformed_two_forms_and_the_unintegrated_curvature_and_paired_electric_currents_before_any_cost_vanishes H D σ θ z v w).2.2.2.2.2
  obtain ⟨E,hE,dE⟩:=kn_actual_the_same_restricted_real_spacetime_two_form_gives_a_global_density_vector_with_its_own_true_divergence_on_any_original_marked_metric_atlas_even_if_the_form_is_not_closed P o B sB alt overlap sym
  obtain ⟨Z,hZ,dZ⟩:=kn_actual_the_twice_raised_original_section_curvature_and_the_original_stationary_covector_glue_to_one_genuine_smooth_metric_atlas_field_with_its_true_intrinsic_divergence P Ω b sΩ sb overlap sym
  refine ⟨E,Z,hE,hZ,?_,?_⟩
  · intro p;rw [hE];exact dE p
  · intro p;rw [hZ];exact dZ p
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_on_one_genuine_physical_section_the_original_Komar_orientation_and_the_same_actual_projective_Maxwell_forms_supply_both_global_native_Dirac_currents_and_both_written_divergences_with_no_independent_orientation_or_vector_field
