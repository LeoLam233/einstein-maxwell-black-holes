import TOD6_OTHER_END_ACTUAL_EVERY_POSITIVE_COMBINATION_OF_THE_TRUE_OUTGOING_FUTURE_AND_PAST_GENERATORS_AT_A_SELECTED_CORNER_STRICTLY_ENTERS_EACH_OF_THE_TWO_INEQUALITIES_OF_THAT_SAME_LABELLED_EXTERIOR_WEDGE
import TOD6_OTHER_END_ACTUAL_BOTH_ACTUAL_SPATIAL_NULL_AXES_HAVE_POSITIVE_FIRST_DERIVATIVE_OF_THE_SAME_CORNER_GAP_AT_THE_ORIGINAL_INTERSECTION_AND_A_COMMON_SMOOTH_FIELD_GERM_R3
import TOD6_OTHER_END_ACTUAL_A_TRUE_SPACETIME_DEFINING_FUNCTION_OF_A_FINITE_S1_FACE_PAYS_THE_ORIENTED_NULL_JET_IN_THE_SELECTED_NATIVE_CORNER_CHART_REGARDLESS_OF_THE_SMOOTHING_CHART

namespace EMClassification
open Set Filter Function Topology Tod4
open scoped Topology ContDiff Manifold
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 10000000 in
/-- The *same* smooth spacelike finite cut admits a tangent directed
strictly into both true sides of the selected double corner. The
upper outgoing future null and lower outgoing past null have opposite
signed defining derivatives. Normalize them by those derivatives and
add them. One resulting tangent increases each actual signed face.
No spacelike coordinate axis picked in advance is required. -/
theorem ClassificationInput.OriginalOneSideCornerJetBox.actualS1_the_same_smooth_finite_cut_has_one_tangent_inward_for_both_of_its_true_selected_null_faces
    {H : ClassificationInput (M:=M) (S:=S)} {p : M} (D : H.OriginalOneSideCornerJetBox p)
    (T : FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0))))
    (S₁ : Set M) (ρ : M→ℝ) (ρS : ContMDiffAt STModel RModel ∞ ρ p) (ρ₀ : ρ p=0)
    (face : ∀ᶠ q in 𝓝 p,ρ q=0↔q∈S₁)
    (sp : ∀ w : TVec p,w≠0→mfderiv STModel RModel ρ p w=0→0<H.g p w w) :
    let e := extChartAt STModel p
    let z := e p
    let du := fderiv ℝ D.upperSpatialContinuation 0
    let dl := fderiv ℝ D.lowerSpatialContinuation 0
    ∃ (θ : SpaceTimeModel→ℝ) (v : SpaceTimeModel),
      θ z=0∧ContDiffAt ℝ ∞ θ z∧(∀ᶠ q in 𝓝 z,θ q=0↔e.symm q∈S₁)∧
      fderiv ℝ θ z (D.frame (1,0))≠0∧fderiv ℝ θ z v=0∧
      dl (D.frame.symm v).2<(D.frame.symm v).1∧
      (D.frame.symm v).1<du (D.frame.symm v).2 := by
  intro e z du dl
  let k := D.nativeCornerSheetNullAxis D.upperSpatialContinuation 0
  let l := -D.nativeCornerSheetNullAxis D.lowerSpatialContinuation 0
  obtain ⟨θ,zero,S,up,down,kernel,graph⟩ :=
    D.the_original_ambient_spacelike_defining_function_produced_in_any_S1_temporal_room_can_be_read_in_the_selected_corner_chart_and_normalized_on_its_two_actual_null_axes
      T S₁ ρ ρS ρ₀ face sp
  let ℓ := fderiv ℝ θ z
  have L : 0< -ℓ l := neg_pos.mpr down
  let c := (-ℓ l)⁻¹
  have cp : 0<c := inv_pos.mpr L
  let v := k+c•l
  have tangent : ℓ v=0 := by
    change ℓ (k+c•l)=0
    rw [map_add,map_smul,smul_eq_mul,show ℓ k=1 from up]
    have eq : c*(-ℓ l)=1 := inv_mul_cancel₀ L.ne'
    rw [mul_neg] at eq
    linarith only [eq]
  have vertical : ℓ (D.frame (1,0))≠0 := by
    intro E
    have non : D.frame (1,0)≠0 := by
      intro N
      have M : (1,0)=(0:ℝ×SpaceModel) := D.frame.injective (N.trans (D.frame.map_zero.symm))
      exact one_ne_zero (congrArg Prod.fst M)
    have pos := kernel _ non E
    have neg : chartB (coordTensor H.g p) z (D.frame (1,0)) (D.frame (1,0))<0 := by
      rw [chartB_read_at_source _ p p (mem_extChartAt_source p)]
      exact T.1
    exact (not_lt_of_ge pos.le) neg
  let G := coordTensor H.g p
  let a := -chartGradient G (originalCornerAmbientConormal D.frame du) z
  let b := chartGradient G (originalCornerAmbientConormal D.frame dl) z
  have uD : DifferentiableAt ℝ D.upperSpatialContinuation 0 :=
    (D.both_selected_original_corner_heights_and_their_genuine_native_spatial_null_fields_are_smooth_on_a_single_shared_open_spatial_germ.self_of_nhds
      D.upperSpatialContinuation (by simp)).1.differentiableAt (by simp)
  have dD : DifferentiableAt ℝ D.lowerSpatialContinuation 0 :=
    (D.both_selected_original_corner_heights_and_their_genuine_native_spatial_null_fields_are_smooth_on_a_single_shared_open_spatial_germ.self_of_nhds
      D.lowerSpatialContinuation (by simp)).1.differentiableAt (by simp)
  have atLip := D.physical_time_lip_eventually_reads_both_original_continuations.self_of_nhds
  have time₀ : D.timeActualLip 0=0 := by
    change D.bPlus (D.spatialActualLip 0)=0
    rw [D.spatialActualLip_zero,D.hp0]
  have top₀ : D.upperSpatialContinuation 0=0 := by
    simpa only [D.spatialActualLip_zero,time₀] using atLip.1.symm
  have low₀ : D.lowerSpatialContinuation 0=0 := by
    simpa only [D.spatialActualLip_zero,time₀] using atLip.2.symm
  have real (h : SpaceModel→ℝ) (h₀ : h 0=0) :
      D.nativeCornerSheetEvent h 0=z := by
    change z+D.frame (h 0,0)=z
    rw [h₀,←Prod.zero_eq_mk,map_zero,add_zero]
  have ak : k=a := by
    dsimp only [k,a]
    rw [(D.the_actual_native_sheet_field_defined_by_its_own_ambient_graph_height_is_exactly_the_metric_dual_of_that_same_graphs_written_conormal_at_every_smooth_graph_event
      D.upperSpatialContinuation 0 uD).2,real D.upperSpatialContinuation top₀]
  have bl : l=b := by
    dsimp only [l,b]
    rw [(D.the_actual_native_sheet_field_defined_by_its_own_ambient_graph_height_is_exactly_the_metric_dual_of_that_same_graphs_written_conormal_at_every_smooth_graph_event
      D.lowerSpatialContinuation 0 dD).2,real D.lowerSpatialContinuation low₀]
    simp only [neg_neg]
    rfl
  have enters := D.every_strictly_positive_combination_of_the_two_actual_outgoing_generators_points_into_both_individual_defining_inequalities_of_the_same_original_selected_wedge
    T 1 c zero_lt_one cp
  have eqv : v=(1:ℝ) • a+c • b := by
    change k+c • l=_
    rw [ak,bl,one_smul]
  change 0<(D.frame.symm ((1:ℝ) • a+c • b)).1-dl (D.frame.symm ((1:ℝ) • a+c • b)).2 ∧
    0<du (D.frame.symm ((1:ℝ) • a+c • b)).2-(D.frame.symm ((1:ℝ) • a+c • b)).1 at enters
  rw [←eqv] at enters
  exact ⟨θ,v,zero,S,graph,vertical,tangent,sub_pos.mp enters.1,sub_pos.mp enters.2⟩


end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.actualS1_the_same_smooth_finite_cut_has_one_tangent_inward_for_both_of_its_true_selected_null_faces
