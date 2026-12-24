import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_SECOND_FIELD_IS_PAIRED_WITH_ITS_INTRINSIC_SPACETIME_HODGE_FOR_THE_ACTUAL_TRANSFORMED_LORENTZ_METRIC_ON_ALL_MARKED_GRAPH_ROOMS_FROM_ONLY_THE_FIRST_STRICT_LAPSE_M93
import TOD2_C30R_ACTUAL_ONE_GENUINE_DIRAC_ATLAS_AND_THE_REGISTERED_ZERO_FIRST_ELECTRIC_AND_MAGNETIC_ROWS_GIVE_THE_ENTIRE_PHYSICAL_FIRST_FIELD_ON_EVER_HCC9C201248_M141
import TOD2_C30R_ACTUAL_THE_ORIGINAL_STATIONARY_INPUT_AND_ONE_SMOOTH_TRUE_SECTION_TRANSPORT_BOTH_GLOBAL_TRANSFORMED_MAXWELL_FORMS_AND_ANY_FIRST_FIELD_HCB28516528_M158

/-! Use the source witness really selected on each quotient orbit. The conjugate magnetic field is fixed by the original spacetime orientation on this very section; finite original Killing translations then determine it on every event of the DOC, even wherever T is spacelike. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford SpinEnd PairedGeometry RestHarmonic StationaryTransform StationaryRotation StationaryRicci ChartCovariance KNConverse ConverseGlue
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
theorem kn_actual_the_single_original_dirac_source_at_each_marked_orbit_determines_the_entire_imaginary_second_Maxwell_tensor_on_that_actual_section_and_its_value_on_every_original_Killing_translate_without_any_extra_Hodge_identification
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (os:∀q,H.actualOrbitProjection (σo q)=q) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val) (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (la:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (orient:KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C)
    (θ:ℝ) (slots:OrbitSpace H.flow H.outside→ActualPairSlot) (K₀:OrbitSpace H.flow H.outside→M3)
    (E₁ X db:OrbitSpace H.flow H.outside→V3) (b₀:OrbitSpace H.flow H.outside→ℝ)
    (source:∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q (slots q) (K₀ q) (E₁ q) (X q) (db q) (b₀ q))
    :
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let Z:=knActualGlobalOriginalHorizontalSecondFieldAt H D σ
    let G:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let starF:=actualOrientedDual D.orientation G (fun x=>(Z x).1)
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
      ∀q:OrbitSpace H.flow H.outside,
        let x:=(σ q).val
        (Z x).2=starF x ∧ ∀t:ℝ,let L:=mfderiv STModel STModel (H.flow.eval t) x
          ∀v w:TVec x,(Z (H.flow.eval t x)).2 (L v) (L w)=starF x v w:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro Z G starF ss ec ei q x
  let e:=C.chart q
  let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
  let s:=fun v:E=>(restMassActualProductChartRead W e D.a⁻¹ v).val
  let y:=restTimeWrittenSlice 0 (e q)
  have center:s y=x:=(kn_actual_every_true_orbit_chart_of_a_genuine_horizontal_section_has_the_original_physical_center_and_a_surjective_four_dimensional_tangent_at_its_literal_zero_clock H D σ sec C q ss (ec q) (ei q)).1
  obtain ⟨P,nq,nr,ny,_,_,_,_⟩:=source q
  have proper:=kn_actual_the_Hodge_positive_center_mark_of_one_genuine_orbit_atlas_transports_the_same_orientation_to_every_point_of_every_registered_original_affine_room_with_that_chart_and_physical_clock H D σ C orient q P nq nr
  have proj:restActualGraphProjection y∈e.target:=by
    change restActualGraphProjection (restTimeWrittenSlice 0 (e q))∈e.target
    rw [rest_actual_graph_projection_slice]
    exact e.map_source (C.memSource q)
  have own:(Z (s y)).2=starF (s y):=
    kn_actual_all_tangent_vectors_of_the_real_horizontal_second_Maxwell_field_have_its_actual_intrinsic_transformed_metric_Hodge_as_their_complex_companion_in_every_marked_room_including_the_original_ergosurface H D σo σ os n un la e (σ q) ss (ei q) P nr proper y ny proj
  rw [center] at own
  have inv:KnActualOriginalDOCPhysicalTensorInvariant H (fun z=>(Z z).2):=
    (kn_actual_the_real_section_clock_and_the_original_four_physical_source_forms_force_both_global_projectively_rotated_Maxwell_fields_to_be_stationary_in_their_two_real_parts_on_the_entire_original_DOC H D σ θ ss).2.2
  refine ⟨own,?_⟩
  intro t L v w
  exact (inv t x (σ q).property v w).trans (congrArg (fun b:ChartBilinear=>b v w) own)

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_single_original_dirac_source_at_each_marked_orbit_determines_the_entire_imaginary_second_Maxwell_tensor_on_that_actual_section_and_its_value_on_every_original_Killing_translate_without_any_extra_Hodge_identification
