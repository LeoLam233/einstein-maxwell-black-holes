import TOD2_C30R_ACTUAL_THE_ENTIRE_REAL_STATIONARY_ACTION_ON_THE_GENUINE_POLAR_SECTION_DIFFERENTIATES_INTO_ITS_ONE_ORIGINAL_KILLING_COLUMN_AND_ALL_THREE_TRUE_SECTION_COLUMNS_AND_PRESERVES_THE_FULL_TRANSFORMED_METRIC_M366_R2
import TOD2_C30R_ACTUAL_THE_TRUE_SECTION_CLOCK_AND_ORIENTED_PHYSICAL_HODGE_COMMUTE_WITH_THE_ORIGINAL_STATIONARY_FLOW_AT_ALL_TIMES_THROUGHOUT_THE_DOC_FOR_EVERY_VECTOR_AND_EVERY_INVARIANT_TWO_TENSOR_RAW_M125
import TOD2_FORWARD_KN_ACTUAL_THE_RAW_ADM_ERNST_AND_THE_ORIGINAL_KILLING_SECTION_DEFINE_ONE_GLOBAL_TRANSFORMED_METRIC_WHOSE_NATIVE_TENSOR_PULL_IS_THE_CERTIFIED_FORWARD_TRANSFORM_M83
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_ADM_ERNST_AND_SECOND_RADIAL_POTENTIAL_DESCEND_TO_THE_PHYSICAL_ORBIT_ON_EVERY_SECTION_AND_THEIR_OWN_HARMONIC_OUTER_TAIL_AUTOMATICALLY_ESCAPES_M73
import TOD2_FORWARD_KN_ACTUAL_AN_ACTUAL_NORMALIZED_STATIONARY_SECTION_AND_ITS_ORIGINAL_CHARTS_OWN_THE_FULL_RANK_FOR_THE_KOMAR_HODGE_SIGN_AND_EVERY_SP_H45A007F96F_M106
import TOD2_FORWARD_KN_ACTUAL_THE_SAME_PHYSICAL_FOUR_DIMENSIONAL_GAUSS_ADAPTATION_COMPUTES_BOTH_THE_TRUE_ATLAS_METRIC_AND_THE_COVARIANT_SHIFT_IN_EVERY_ORIGINAL_GRAPH_ROOM_M63
import STATIONARY_GENERATOR_PUSHFORWARD

namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Matrix BigOperators Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/- The horizontal metric is built from the old Killing field, marked Ernst
potential and same section clock. The actual all-time invariance of that
metric follows before any causal character of T or branch is known. -/
set_option maxHeartbeats 5000000 in
theorem kn_actual_the_true_horizontal_metric_of_an_original_section_is_a_stationary_spacetime_tensor_everywhere_on_the_genuine_DOC_even_inside_an_ergoregion
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let g₀:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    ContMDiff CutModel STModel ∞ σ → ∀(t:ℝ)(x:M),x∈H.outside→∀u v:TVec x,
      g₀ (H.flow.eval t x) (mfderiv STModel STModel (H.flow.eval t) x u) (mfderiv STModel STModel (H.flow.eval t) x v)=g₀ x u v:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro g₀ ss t x hx u v
  exact kn_actual_the_genuine_global_transformed_original_metric_is_stationary_in_all_spacetime_directions_for_the_same_complete_Killing_flow_and_the_same_section_even_at_its_ergosurface H D σ ss t x hx u v

/- In *each* orbit chart of the marked section, all three-by-three spatial
pairings of the transformed metric at every original clock agree exactly
with the Gram matrix of that section. This uses true stationarity and the
actual section, not preidentified model coordinates. -/
set_option maxHeartbeats 5000000 in
theorem kn_actual_the_native_spatial_block_of_the_transformed_metric_at_every_original_stationary_clock_is_exactly_the_same_marked_section_Gram_in_every_true_orbit_chart
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let κ:=fun q=>(σ q).val
    let g₀:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    (∀q y,C.metric q y=knActualOriginalSectionIntrinsicMetric C κ g₀ q y) →
    ∀q,let e:=C.chart q
      let s:=fun z:E=>(restMassActualProductChartRead W e D.a⁻¹ z).val
      ∀y∈e.target,∀t:ℝ,restMassPhysicalSpatialBlock (restMassActualNativeSpacetimeTensorPull s g₀) (restTimeWrittenSlice t y)=C.metric q y:=by
  classical
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro κ g₀ W ss ce ci native q e s y hy t
  have st:=kn_actual_the_true_horizontal_metric_of_an_original_section_is_a_stationary_spacetime_tensor_everywhere_on_the_genuine_DOC_even_inside_an_ergoregion H D σ ss
  -- To apply the finite-translation statement only the value pull-law is
  -- needed. The extension by zero is used solely outside this invariant open
  -- set; no boundary smoothness of this auxiliary extension is asserted.
  let G:MetricField M:=fun x=>if x∈H.outside then g₀ x else 0
  have stat:StationaryTensor H.flow G:=by
    intro r
    refine ⟨(H.metric_stationary r).1,?_⟩
    intro x a b
    by_cases h:x∈H.outside
    · simpa only [G,if_pos h,if_pos (H.outside_stationary r h)] using (st r x h a b).symm
    · have nh:H.flow.eval r x∉H.outside:=by
        intro bad
        have k:=H.outside_stationary (-r) bad
        rw [←H.flow.add,neg_add_cancel,H.flow.zero] at k
        exact h k
      simp only [G,if_neg h,if_neg nh,ContinuousLinearMap.zero_apply]
  have live(B:E):s B∈H.outside:=(restMassActualProductChartRead W e D.a⁻¹ B).property
  have same(B:E):restMassActualNativeSpacetimeTensorPull s G B=restMassActualNativeSpacetimeTensorPull s g₀ B:=by
    ext i j
    change G (s B) _ _=g₀ (s B) _ _
    rw [show G (s B)=g₀ (s B) from if_pos (live B)]
  let y₀:=restTimeWrittenSlice 0 y
  let y₁:=restTimeWrittenSlice t y
  have shift:y₀+t • eAxis 0=y₁:=by
    change ((0:ℝ) • eAxis 0+restSpatialToSpaceTime y)+t • eAxis 0=t • eAxis 0+restSpatialToSpaceTime y
    rw [zero_smul,zero_add,add_comm]
  have ds(u:ℝ):MDifferentiableAt NativeSpaceTimeModel STModel s (restTimeWrittenSlice u y):=by
    have yt:restActualGraphProjection (restTimeWrittenSlice u y)∈e.target:=by rwa [rest_actual_graph_projection_slice]
    exact (kn_actual_every_actual_sheared_Killing_section_chart_on_its_whole_target_reads_its_true_physical_clock_and_all_four_jets_without_a_preferred_chart_label H D σ e _ ss (ci q) yt).1.mdifferentiableAt (by simp)
  let h:=fun q=>(D.product.symm (σ q)).1
  have flow(r:ℝ)(q:OrbitSpace H.flow H.outside):(W (r,q)).val=H.flow.eval r (W (0,q)).val:=
    rest_mass_actual_graph_global_product_has_same_flow D.product h D.flow r q
  have near:(fun z:E=>s (z+t • eAxis 0))=ᶠ[𝓝 y₀]H.flow.eval (D.a⁻¹*t)∘s:=Eventually.of_forall
    (fun z=>rest_mass_actual_product_chart_translation_is_original_flow (H:=H) W e D.a⁻¹ flow z t)
  have atOne:MDifferentiableAt NativeSpaceTimeModel STModel s (y₀+t • eAxis 0):=by rw [shift];exact ds t
  have rel:=rest_mass_actual_native_finite_translation_reads_same_tensor H.flow s G stat y₀ t D.a⁻¹ (ds 0) atOne near
  rw [shift,same,same] at rel
  have thin:restMassActualNativeSpatialSectionPull (κ∘e.symm) g₀ y=
      restMassPhysicalSpatialBlock (restMassActualNativeSpacetimeTensorPull s g₀) y₀:=
    (kn_actual_on_every_actual_original_orbit_chart_the_normalized_clock_section_itself_pays_full_ambient_frame_rank_for_its_own_Komar_orientation_and_identifies_all_original_thin_tensor_slots_without_an_independent_rank_input H D σ sec C ss ce ci).2.2 q g₀ y hy
  calc
    _=restMassPhysicalSpatialBlock (restMassActualNativeSpacetimeTensorPull s g₀) y₀:=
      congrArg (fun A:FourMatrix=>Matrix.of (fun i j:Ix3=>A i.succ j.succ)) rel
    _=knActualOriginalSectionIntrinsicMetric C κ g₀ q y:=thin.symm
    _=C.metric q y:=(native q y).symm
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_horizontal_metric_of_an_original_section_is_a_stationary_spacetime_tensor_everywhere_on_the_genuine_DOC_even_inside_an_ergoregion
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_native_spatial_block_of_the_transformed_metric_at_every_original_stationary_clock_is_exactly_the_same_marked_section_Gram_in_every_true_orbit_chart
