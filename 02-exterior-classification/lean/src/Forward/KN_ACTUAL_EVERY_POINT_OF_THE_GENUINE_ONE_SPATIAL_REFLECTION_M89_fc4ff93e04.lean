import TOD2_FORWARD_KN_ACTUAL_THE_POSITIVE_HODGE_SPATIAL_RELABELING_IS_A_TRUE_SMOOTH_ORBIT_CHART_WHOSE_ZERO_SECTION_CLOCK_AND_ALL_FOUR_RAW_PRODUCT_COORDINATES_ARE_THE_PHYSICAL_REFLECTION_M87
import TOD2_FORWARD_KN_ACTUAL_AFTER_POSITIVE_ADM_RETIMING_EACH_GIVEN_ORIGINAL_SPATIAL_SECTION_CHART_ITSELF_IS_A_TRUE_STATIONARY_SOURCE_BOX_WITHOUT_AN_UNKNOWN_CHANGE_OF_CLOCK_OR_ORBIT_M85
import TOD2_FORWARD_KN_ACTUAL_A_POSITIVELY_ORIENTED_ORIGINAL_SECTION_CHART_KEEPS_ITS_EXACT_COORDINATES_IN_THE_RAW_ADM_EINSTEIN_MAXWELL_SOURCE_AND_THE_FULL_HORIZONTALLY_TRANSFORMED_METRIC_M86
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic StationaryRotation StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_a_positive_spatial_orbit_marking_for_the_physical_spacetime_Hodge_exists_at_every_genuine_original_section_point_and_can_be_obtained_from_any_given_label_without_a_new_gauge
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (q:OrbitSpace H.flow H.outside) (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (qe:q∈e.source):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let α:=D.a⁻¹
    let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
    let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
    let p:H'.outside:=⟨(σ q).val,reg.symm ▸ (σ q).property⟩
    let o:=knActualOrientationOnIdenticalOriginalRegion reg D.orientation
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn CutModel NativeSpaceModel ∞ e e.source → ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    ∃a:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel,
      (a=e ∨ a=knActualReflectedPhysicalOrbitChart e) ∧ q∈a.source ∧
      ContMDiffOn CutModel NativeSpaceModel ∞ a a.source ∧ ContMDiffOn NativeSpaceModel CutModel ∞ a.symm a.target ∧
      let y:=actualAxisRepack.symm (0,a q)
      let f:=fun z:E=>extChartAt STModel p.val (restMassActualProductChartRead W a α z).val
      0<o.sign p.val (f y)*(actualChartJacobian f y).det:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro α H' reg p o W ss ec ei
  let f:=fun z:E=>extChartAt STModel p.val (restMassActualProductChartRead W e α z).val
  let y:=actualAxisRepack.symm (0,e q)
  obtain ⟨P,Pq,_,read,_⟩:=kn_actual_an_arbitrary_smooth_orbit_chart_of_the_given_section_is_itself_a_genuine_Maxwell_source_box_in_the_positive_ADM_clock_at_its_own_physical_center H D σ sec q e qe ss ec ei
  have F:P.coordinates=f:=by funext z;change extChartAt STModel p.val (P.read z).val=_;rw [read]
  have hy:y∈P.dom:=by change actualAxisRepack.symm (0,e q)∈actualAffineTimeCell P.q P.radius;rw [←Pq];exact (actual_affineTimeCell_geometry _ _ P.radius_pos).2.2.1
  have u:(actualChartJacobian f y).det≠0:=by rw [←F];exact isUnit_iff_ne_zero.mp (P.unit y hy)
  have sig:o.sign p.val (f y)≠0:=by
    rw [←F]
    rcases o.sign_unit p.val _ (P.chart_original_domain hy).1 (P.chart_original_domain hy).2 with h|h <;> rw [h] <;> norm_num
  by_cases mark:0<o.sign p.val (f y)*(actualChartJacobian f y).det
  · exact ⟨e,Or.inl rfl,qe,ec,ei,mark⟩
  · let a:=knActualReflectedPhysicalOrbitChart e
    let y':=actualAxisRepack.symm (0,a q)
    obtain ⟨dom,_,aC,aI,sp,center⟩:=kn_actual_the_reflected_spatial_orbit_chart_has_the_identical_smooth_native_source_and_is_the_physical_four_dimensional_clock_preserving_reflection_on_the_entire_product H W e α ec ei
    have c:spatialAxisReflection y'=y:=center q
    have ff:(fun z:E=>extChartAt STModel p.val (restMassActualProductChartRead W a α z).val)=(fun z=>f (spatialAxisReflection z)):=by
      funext z;rw [sp]
    have diff:DifferentiableAt ℝ f (spatialAxisReflection y'):=by rw [c,←F];exact (P.coordinates_smooth.contDiffAt (P.dom_open.mem_nhds hy)).differentiableAt (by simp)
    refine ⟨a,Or.inr rfl,dom.symm ▸ qe,aC,aI,?_⟩
    change 0<o.sign p.val ((fun z:E=>extChartAt STModel p.val (restMassActualProductChartRead W a α z).val) y')*(actualChartJacobian (fun z:E=>extChartAt STModel p.val (restMassActualProductChartRead W a α z).val) y').det
    rw [ff,actual_reflect_writtenJacobian f y' diff,c,mul_neg]
    change 0< -(o.sign p.val (f (spatialAxisReflection y'))*(actualChartJacobian f y).det)
    rw [c]
    exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt mark) (mul_ne_zero sig u))

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_positive_spatial_orbit_marking_for_the_physical_spacetime_Hodge_exists_at_every_genuine_original_section_point_and_can_be_obtained_from_any_given_label_without_a_new_gauge
