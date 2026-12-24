import TOD2_FORWARD_KN_ACTUAL_THE_POSITIVE_FOUR_DIMENSIONAL_ORIGINAL_PRODUCT_CHART_AND_THE_TRUE_INDUCED_THREE_DIMENSIONAL_SECTION_ORIENTATION_HAVE_ID_HE6F5D8DC76_M110
import TOD2_FORWARD_KN_ACTUAL_THE_RAW_SPACETIME_AND_TWO_GENUINE_SECTIONS_BUILD_ONE_HODGE_POSITIVE_PHYSICAL_METRIC_ATLAS_AT_ALL_ORBIT_POINTS_WITH_THE_SAME_CLOCK_ON_EVERY_CHART_M89
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic ChartCovariance StationaryRicci SpinClifford
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_marked_four_dimensional_affine_Ernst_box_of_the_positive_ADM_clock_forces_the_same_original_Dirac_section_point_sign_to_equal_positive_one_on_a_common_whole_neighborhood
    (H:ClassificationInput (M:=M) (S:=S)) (o:ActualOrientationOn H.outside) (α:ℝ) (ap:0<α) (κ:SpaceModel→M) (D:Set SpaceModel)
    (op:IsOpen D) (sm:ContMDiffOn NativeSpaceModel STModel ∞ κ D) (sub:MapsTo κ D H.outside) (x:SpaceModel) (hx:x∈D):
    let H':=knActualInputAtPositiveMarkedStationaryClock H α ap
    ∀(pt:H'.outside)(P:ActualAffinePhysicalBox H' pt),κ x=pt.val →
      let f:=P.coordinates
      let y:=restTimeWrittenSlice 0 x
      y∈P.dom → ((extChartAt STModel pt.val)∘κ)=ᶠ[𝓝 x](f∘restTimeWrittenSlice 0) →
      0<o.sign pt.val (f y)*(actualChartJacobian f y).det →
      restMassActualNativeSectionPointSign H o κ=ᶠ[𝓝 x](fun _=>(1:ℝ)):=by
  intro H' pt P ptEq f y hy read plus
  have fd:DifferentiableAt ℝ f y:=((P.coordinates_smooth y hy).contDiffAt (P.dom_open.mem_nhds hy)).differentiableAt (by simp)
  have loc:P.coordinates y∈(extChartAt STModel pt.val).target:=(P.chart_original_domain hy).1
  have src:=P.generator_coordinate y hy
  have gen:writtenGenerator H'.flow pt.val (f y)=α • writtenGenerator H.flow pt.val (f y):=by
    rw [writtenGenerator_eq_actual H' pt.val (f y) loc,writtenGenerator_eq_actual H pt.val (f y) loc]
    let χ:=extChartAt STModel pt.val
    let u:=χ.symm (f y)
    change mfderiv STModel NativeSpaceTimeModel χ u (α • H.T u) = α • mfderiv STModel NativeSpaceTimeModel χ u (H.T u)
    exact (mfderiv STModel NativeSpaceTimeModel χ u).map_smul α (H.T u)
  have tt:fderiv ℝ f y (eAxis 0)=α • writtenGenerator H.flow (κ x) (f y):=by rw [ptEq];exact src.trans gen
  have rr:((extChartAt STModel (κ x))∘κ)=ᶠ[𝓝 x](f∘restTimeWrittenSlice 0):=by rw [ptEq];exact read
  have oo:0<o.sign (κ x) (f y)*(actualChartJacobian f y).det:=by rw [ptEq];exact plus
  obtain ⟨price,sign⟩:=kn_actual_a_true_Hodge_positive_stationary_product_chart_orients_the_genuine_original_zero_section_positively_even_when_the_selected_ADM_Killing_clock_is_positively_retimed H o κ x (sub hx) α ap f fd rr tt oo
  have nonzero:(restMassActualNativeSectionAmbientFrame H κ (κ x) x).det≠0:=by
    intro zero
    rw [price,zero,mul_zero,mul_zero] at oo
    exact (lt_irrefl _) oo
  have near:=rest_mass_actual_native_section_point_sign_local H o κ D op sm sub x hx nonzero
  rw [sign] at near
  exact near
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_marked_four_dimensional_affine_Ernst_box_of_the_positive_ADM_clock_forces_the_same_original_Dirac_section_point_sign_to_equal_positive_one_on_a_common_whole_neighborhood
