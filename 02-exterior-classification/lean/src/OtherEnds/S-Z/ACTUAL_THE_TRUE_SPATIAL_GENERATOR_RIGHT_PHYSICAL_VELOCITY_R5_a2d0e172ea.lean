import TOD6_OTHER_END_ACTUAL_ACROSS_THE_REAL_POSITIVE_SIDE_EACH_OF_THE_TWO_ACTUAL_CORNER_SHEETS_HAS_ITS_OWN_NONNULL_GENERATOR_AND_THE_PROJECTED_SPATIAL_ODE_RECONSTRUCTS_THAT_SAME_PHYSICAL_NULL_VECTOR_R5
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.OriginalOneSideCornerJetBox.an_actual_outward_spatial_sheet_trajectory_has_exactly_its_own_physical_nonzero_null_velocity_at_every_real_selected_positive_side_instant
    [MeasurableSpace M] [BorelSpace M] {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p)
    (h:SpaceModel→ℝ) (sel:h∈({D.upperSpatialContinuation,D.lowerSpatialContinuation}:Set (SpaceModel→ℝ)))
    (c:ℝ→SpaceModel) (s a:ℝ) (nz:a≠0) (win:c s∈D.physicalSpatialJetWindow)
    (ode:HasDerivAt c (a • D.nativeSpatialNullAxis h (c s)) s):
    let E:=D.nativeCornerSheetEvent h
    let V:=a • D.nativeCornerSheetNullAxis h (c s)
    E (c s)∈(extChartAt STModel p).target ∧ V≠0 ∧ chartB (coordTensor H.g p) (E (c s)) V V=0 ∧ HasDerivAt (E ∘ c) V s:=by
  obtain ⟨target,k0,kk,reads⟩:=D.inside_its_actual_selected_open_side_both_physical_horizon_graphs_have_nonzero_null_axes_and_their_native_spatial_flows_have_the_exact_ambient_tangent (c s) win h sel
  obtain ⟨u,l,_,_,_,_,_⟩:=D.the_genuine_positive_spatial_window_reads_both_original_sheet_heights_their_true_differentials_the_real_chart_domain_and_the_two_actual_horizon_points (c s) win
  obtain ⟨⟨gu,_⟩,⟨gl,_⟩⟩:=D.physical_spatial_jet_window_matches_both_original_jets (c s) win
  have dh:DifferentiableAt ℝ h (c s):=by
    rcases Set.mem_insert_iff.mp sel with e|e
    · rw [e];exact gu.congr_of_eventuallyEq u
    · rw [Set.mem_singleton_iff.mp e];exact gl.congr_of_eventuallyEq l
  have he:DifferentiableAt ℝ (D.nativeCornerSheetEvent h) (c s):=
    (D.frame.differentiableAt.comp (c s) (dh.prodMk differentiableAt_id)).const_add (extChartAt STModel p p)
  have j:=he.hasFDerivAt.comp_hasDerivAt s ode
  have get:HasDerivAt (D.nativeCornerSheetEvent h ∘ c) (a • D.nativeCornerSheetNullAxis h (c s)) s:=by
    simpa only [map_smul,reads] using j
  refine ⟨target,smul_ne_zero nz k0,?_,get⟩
  simp only [map_smul,smul_apply,smul_eq_mul,kk,mul_zero]
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.an_actual_outward_spatial_sheet_trajectory_has_exactly_its_own_physical_nonzero_null_velocity_at_every_real_selected_positive_side_instant
