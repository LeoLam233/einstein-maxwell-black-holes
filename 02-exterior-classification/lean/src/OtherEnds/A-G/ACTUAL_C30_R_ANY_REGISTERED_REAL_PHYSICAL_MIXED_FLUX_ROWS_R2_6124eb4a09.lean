import TOD2_FORWARD_KN_ACTUAL_A_SINGLE_ORIGINAL_MARKED_COMPACT_BIFURCATION_FACE_HAS_ALL_FOUR_TRUE_ELECTROMAGNETIC_AND_KOMAR_HODGE_MIXED_SCREEN_ROWS_ZERO_ON_BOTH_ORIGINAL_NULL_AXES_M106
import TOD6_OTHER_END_ACTUAL_SAME_SELECTED_CORNER_SIGNS_AND_KILLING_KERNELS
import TOD6_OTHER_END_ACTUAL_THE_SAME_SELECTED_CLOSED_DOUBLE_STRATUM_HAS_A_SPECIFIC_SMOOTH_ANGULAR_PROJECTION_AND_ACTUAL_SPACETIME_IMMERSION_READING_EVERY_GENUINE_LABEL
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
open Tod4
local notation "E" => SpaceTimeModel
namespace ClassificationInput.OriginalOneSideCornerJetBox
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
variable {H:ClassificationInput (M:=M) (S:=S)}
theorem the_actual_signed_conormal_rows_of_this_given_registered_original_chamber_annihilate_the_original_stationary_field_all_along_its_own_angular_lip
    (l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))(D:H.OriginalOneSideCornerJetBox l.point)
    (B:Set M)(label:l.germ=𝓝[B] l.point)(writtenSide:D.actualChosenSideGerm B):
    let p:=l.point
    let V := OriginalCornerTransversePlane D.axis
    let z := extChartAt STModel p p
    let J := fun y : V => z+D.frame (D.timeActualLip y,D.spatialActualLip y)
    ∀ᶠ y in 𝓝 (0:V),
      let K := Tod4.writtenGenerator H.flow p (J y)
      originalCornerAmbientConormal D.frame
        (fderiv ℝ D.lowerSpatialContinuation (D.spatialActualLip y)) K = 0 ∧
      originalCornerAmbientConormal D.frame
        (fderiv ℝ D.upperSpatialContinuation (D.spatialActualLip y)) K = 0:=by
  intro p
  let e:=extChartAt STModel p
  obtain ⟨A,f,g,_ao,_cl,_in,hPred,hRF,hRG,_f0,_g0,hf,hg,_df,_dg,hSign⟩:=D.actual_corner_same_original_ambient_signed_defining_germ_with_exact_functions
  have hEqB : ∀ᶠ q in 𝓝 p,q∈B↔q∈A:=by
    filter_upwards [writtenSide,hSign] with q w ss
    rw [ss,hRF,hRG]
    exact w.trans (and_congr (sub_pos.symm) (sub_pos.symm))
  have hLabel:l.germ=𝓝[A] p:=label.trans (nhdsWithin_eq_iff_eventuallyEqSet.mpr (hEqB.mono (fun _ h=>propext h)))
  let V := OriginalCornerTransversePlane D.axis
  let J := fun y : V => e p+D.frame (D.timeActualLip y,D.spatialActualLip y)
  let P := D.sameBoxOriginalWrittenToPhysical
  let Z := fun y : V => ((y,D.lip (y:SpaceModel)),D.timeActualLip y)
  let q : V → M := P ∘ Z
  obtain ⟨hQ,hChart⟩ := D.other_end_actual_native_near_lip_chart_exact
  obtain ⟨B₁,_hBo,_hBi,hBP,hBJ⟩ := D.other_end_actual_same_nearby_lip_is_in_original_selected_side_closure
  have hEq : ∀ᶠ r in 𝓝 p, r ∈ B₁ ↔ r ∈ A := by
    filter_upwards [hPred,hBP] with r hA hB
    exact hB.trans hA.symm
  obtain ⟨W,hWo,hWp,hCl⟩ := other_end_actual_locally_same_side_has_locally_same_closure B₁ A hEq
  have hAQ : ∀ᶠ y in 𝓝 (0:V), q y ∈ closure A := by
    filter_upwards [(show Tendsto q (𝓝 (0:V)) (𝓝 p) from hQ).eventually (hWo.mem_nhds hWp),hBJ] with y hy hB
    exact (hCl (q y) hy).mp hB
  have hOr := H.other_end_actual_separated_label_stationary_near_same_lip l A hLabel q 0 hQ hAQ
  have hRows := D.other_end_actual_two_signed_heights_and_conormals_on_same_near_lip f g hRF hRG
  obtain ⟨U,hUo,hUp,_hUS,hFC,hGC,hD,hU⟩ :=
    other_end_actual_common_open_sign_room_of_written_smooth_germs p A f g hf hg hSign
  filter_upwards [(show Tendsto q (𝓝 (0:V)) (𝓝 p) from hQ).eventually (hUo.mem_nhds hUp),
    hChart,hOr,hRows] with y hy hCh hOrbit hRow
  have hz : J y ∈ e.target := hCh.1
  have hRead : e.symm (J y) = q y := hCh.2.1
  have hzU : J y ∈ e '' U := ⟨q y,hy,hCh.2.2⟩
  have hside (m : M) (hm : m ∈ A ∩ U) :
      0 ≤ f (e m) ∧ 0 ≤ g (e m) := by
    obtain ⟨a,b⟩ := (hU m hm.2).mp hm.1
    exact ⟨a.le,b.le⟩
  obtain ⟨h₁,h₂⟩ := H.other_end_actual_written_Killing_annihilates_same_signed_constraints
    p A U hUo f g hside (J y) hz (hRead.symm ▸ hy) (by rw [hRead]; exact hOrbit)
    hFC hGC (hD _ hzU).1 (hD _ hzU).2 hRow.1 hRow.2.1
  rw [hRow.2.2.1] at h₁
  rw [hRow.2.2.2,neg_apply] at h₂
  exact ⟨h₁,neg_eq_zero.mp h₂⟩


theorem each_registered_true_double_chamber_has_both_native_signed_conormals_annihilating_the_original_Killing_field_on_its_entire_physical_lip_germ_and_all_four_true_mixed_flux_rows_on_both_physical_axes
    (l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))(D:H.OriginalOneSideCornerJetBox l.point)
    (B:Set M)(label:l.germ=𝓝[B] l.point)(writtenSide:D.actualChosenSideGerm B)
    (future:FutureTimelike H.g H.timeDirection l.point (chartBackward l.point l.point (D.frame (1,0)))):
    let p:=l.point
    let Y:=OriginalCornerTransversePlane D.axis
    let z:=extChartAt STModel p p
    let J:=fun y:Y=>z+D.frame (D.timeActualLip y,D.spatialActualLip y)
    let K:=actualExteriorOne (fun y=>H.g y (H.T y))
    let G:=coordTensor H.g p
    writtenGenerator H.flow p z∈(fderiv ℝ J 0).range ∧
    FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0))) ∧
      (∀u:Y,u≠0→0<chartB G z (fderiv ℝ J 0 u) (fderiv ℝ J 0 u)) ∧
      ∀s:ℝ,s=1 ∨ s= -1 →
      ∀h∈({D.upperSpatialContinuation,D.lowerSpatialContinuation}:Set (SpaceModel→ℝ)),∀u:Y,
        let n:=D.nativeCornerSheetNullAxis h 0
        let v:=fderiv ℝ J 0 u
        chartB (coordTensor H.F p) z n v=0 ∧ chartB (writtenFixedHodge G (coordTensor H.F p) s) z n v=0 ∧
        chartB (coordTensor K p) z n v=0 ∧ chartB (writtenFixedHodge G (coordTensor K p) s) z n v=0:=by
  intro p
  have hKT:=the_actual_signed_conormal_rows_of_this_given_registered_original_chamber_annihilate_the_original_stationary_field_all_along_its_own_angular_lip l D B label writtenSide
  let Q:=H.arbitraryOriginalKIDEnd H.selectedEnd
  have original:=Q.other_end_actual_Killing_form_no_mixed_on_supplied_same_lip p D hKT
  intro Y z J K G
  have zeroJ:J 0=z:=by
    have thi:D.timeActualLip (0:Y)=0:=by change D.bPlus (D.spatialActualLip 0)=0;rw [D.spatialActualLip_zero,D.hp0]
    change z+D.frame (D.timeActualLip 0,D.spatialActualLip 0)=z
    rw [thi,D.spatialActualLip_zero,←Prod.zero_eq_mk,map_zero,add_zero]
  have base:=hKT.self_of_nhds
  change originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation (D.spatialActualLip 0)) (writtenGenerator H.flow p (J 0))=0 ∧
    originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation (D.spatialActualLip 0)) (writtenGenerator H.flow p (J 0))=0 at base
  rw [zeroJ,D.spatialActualLip_zero] at base
  have kt:=((D.other_end_actual_same_lip_differential_exact_two_conormal_kernel).2 (writtenGenerator H.flow p z)).mpr base
  refine ⟨kt,future,D.same_box_actual_lip_center_is_spacelike,?_⟩
  have mix(h:SpaceModel→ℝ) (hw:h∈({D.upperSpatialContinuation,D.lowerSpatialContinuation}:Set (SpaceModel→ℝ))) (u:Y):
      chartB (coordTensor K p) z (fderiv ℝ J 0 u) (D.nativeCornerSheetNullAxis h 0)=0:=by
    have idaxis:=D.both_original_sheet_events_at_the_common_lip_have_the_same_center_and_their_spatial_generator_derivatives_are_the_actual_nonzero_physical_null_axis_columns_there h hw
    rw [idaxis.2.1,chartB_read_at_source K p p (mem_extChartAt_source p)]
    rcases Set.mem_insert_iff.mp hw with upper|lower
    · rw [upper];exact (original u).2
    · rw [Set.mem_singleton_iff.mp lower];exact (original u).1
  intro s sg
  have alt(n v:E):chartB (coordTensor K p) z n v= -chartB (coordTensor K p) z v n:=by
    rw [chartB_read_at_source K p p (mem_extChartAt_source p),chartB_read_at_source K p p (mem_extChartAt_source p)]
    change actualExteriorOne _ p _ _= -actualExteriorOne _ p _ _
    rw [actualExteriorOne_eval,actualExteriorOne_eval]
    simp only [exteriorOneAt,sub_apply,ContinuousLinearMap.flip_apply]
    ring
  have primary(h:SpaceModel→ℝ) (hw:h∈({D.upperSpatialContinuation,D.lowerSpatialContinuation}:Set (SpaceModel→ℝ))) (u:Y):
      chartB (coordTensor K p) z (D.nativeCornerSheetNullAxis h 0) (fderiv ℝ J 0 u)=0:=by
    rw [alt,mix h hw u,neg_zero]
  have dual:=D.kn_actual_each_original_selected_corner_chamber_transfers_zero_mixed_components_of_any_actual_spacetime_two_form_to_its_true_native_Hodge_using_the_whole_spacelike_lip_and_both_of_its_own_physical_null_axes future (coordTensor K p) s sg alt
    (fun u=>⟨primary _ (by simp) u,primary _ (by simp) u⟩)
  intro h hw u n v
  have em:=D.kn_actual_the_Faraday_form_of_the_original_classification_input_has_both_zero_mixed_rows_in_the_two_physical_null_axes_and_every_tangent_of_the_identical_actual_selected_bifurcation_face
  refine ⟨em false s h hw u,em true s h hw u,primary h hw u,?_⟩
  rcases Set.mem_insert_iff.mp hw with high|low
  · change chartB _ z (D.nativeCornerSheetNullAxis h 0) (fderiv ℝ J 0 u)=0;rw [high];exact (dual u).2
  · change chartB _ z (D.nativeCornerSheetNullAxis h 0) (fderiv ℝ J 0 u)=0;rw [Set.mem_singleton_iff.mp low];exact (dual u).1
end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.each_registered_true_double_chamber_has_both_native_signed_conormals_annihilating_the_original_Killing_field_on_its_entire_physical_lip_germ_and_all_four_true_mixed_flux_rows_on_both_physical_axes
