import TOD2_FORWARD_KN_ACTUAL_THE_SAME_ORIGINAL_FARADAY_FORM_HAS_NO_MIXED_SLOT_BETWEEN_EITHER_PHYSICAL_NULL_AXIS_AND_THE_COMMON_TWO_DIMENSIONAL_LIP_AT_EVERY_GIVEN_GENUINE_CORNER_M106
import TOD2_FORWARD_KN_ACTUAL_THE_SAME_MARKED_BIFURCATION_ROOM_REMEMBERS_ITS_OWN_PHYSICAL_SIDE_PREDICATE_AND_THE_TRUE_ORIGINAL_KILLING_TANGENCY_TO_ITS_ONE_COMMON_LIP_AT_ONCE_M102
import TOD2_FORWARD_KN_ACTUAL_EVERY_GIVEN_ORIGINAL_BIFURCATION_ROOM_RETURNS_ITS_ACTUAL_SMOOTH_ERNST_AND_CHARGE_AND_INVERSE_GAUSS_MASS_WITHOUT_A_STATIONARY_SQUARE_OR_BOUNDARY_DATA_ASSUMPTION_M103
import TOD6_OTHER_END_ACTUAL_KILLING_FORM_NO_MIXED_ON_SUPPLIED_LIP
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_LIP_SPACELIKE_R5
import TOD2_FORWARD_KN_ACTUAL_THE_TWO_TRUE_NULL_AXES_AND_THE_WHOLE_REAL_TANGENT_PLANE_OF_EACH_SELECTED_BIFURCATING_ROOM_PAY_THE_HODGE_MIXED_ROW_FROM_THE_ORIGINAL_TWO_FORM_ITSELF_M101
open Set Function
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4 Tod3.Recovery Tod3.RestHarmonic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]
local notation "E" => SpaceTimeModel

theorem ClassificationInput.kn_actual_one_marked_original_bifurcation_side_produces_its_actual_Ernst_charge_and_inverse_Gauss_mass_continuations_and_the_four_physical_zero_mixed_rows_and_true_tangential_stationary_field_of_the_identical_edge
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (B:RestActualOriginalPhysicalEndReceipt H τ) (c:ℂ)
    (a:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (hP:a.point∈H.HplusClosed) (hM:a.point∈H.HminusClosed):
    let p:=a.point
    ∃(D:H.OriginalOneSideCornerJetBox p) (side:Set M),IsOpen side ∧ p∈closure side ∧ side⊆H.outside ∧ a.germ=𝓝[side] p ∧
    (∀ᶠ q in 𝓝 p,q∈side ↔ D.lip ((D.sameBoxOriginalWrittenToPhysical.symm q).1.1:SpaceModel)<(D.sameBoxOriginalWrittenToPhysical.symm q).1.2 ∧ q∈H.outside) ∧
    let Y:=OriginalCornerTransversePlane D.axis
    let z:=extChartAt STModel p p
    let J:=fun y:Y=>z+D.frame (D.timeActualLip y,D.spatialActualLip y)
    let K:=actualExteriorOne (fun y=>H.g y (H.T y))
    let G:=coordTensor H.g p
    let χ:=extChartAt STModel p
    let f:=fun y:E=> -(B.a⁻¹^2*H.g (χ.symm y) (H.T (χ.symm y)) (H.T (χ.symm y)))
    (∃(V:Set E) (U Φ:E→ℂ),IsOpen V ∧ χ p∈V ∧ V⊆χ.target ∧
      (∀y∈V,1/4<(U y).re ∧ (1/2:ℝ)<1-f y) ∧ ContDiffOn ℝ ∞ U V ∧ ContDiffOn ℝ ∞ Φ V ∧
      ContDiffOn ℝ ∞ (fun y=>Φ y/U y) V ∧ ContDiffOn ℝ ∞ (fun y=>2*Complex.normSq (U y)/(1-f y)) V ∧
      ∀ᶠ q in 𝓝 p,q∈side → U (χ q)=(1-knActualRawPhysicalMarkedErnst H B q)/2 ∧ Φ (χ q)=c*knActualOriginalCoulombPotentialAt H B q) ∧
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
  obtain ⟨D,future,side,f,g,os,ps,hs,germ,hPred,_,_,_,_,_,_,_,hKT⟩:=H.kn_actual_the_same_marked_finite_corner_produces_its_real_future_frame_the_exact_side_predicate_and_the_original_Killing_lip_kernels_without_forgetting_the_selected_side_between_existential_choices a hP hM
  let Q:=H.arbitraryOriginalKIDEnd H.selectedEnd
  have original:=Q.other_end_actual_Killing_form_no_mixed_on_supplied_same_lip p D hKT
  refine ⟨D,side,os,ps,hs,germ,hPred,?_⟩
  intro Y z J K G χ f₀
  have zeroJ:J 0=z:=by
    have thi:D.timeActualLip (0:Y)=0:=by change D.bPlus (D.spatialActualLip 0)=0;rw [D.spatialActualLip_zero,D.hp0]
    change z+D.frame (D.timeActualLip 0,D.spatialActualLip 0)=z
    rw [thi,D.spatialActualLip_zero,←Prod.zero_eq_mk,map_zero,add_zero]
  have base:=hKT.self_of_nhds
  change originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation (D.spatialActualLip 0)) (writtenGenerator H.flow p (J 0))=0 ∧
    originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation (D.spatialActualLip 0)) (writtenGenerator H.flow p (J 0))=0 at base
  rw [zeroJ,D.spatialActualLip_zero] at base
  have kt:=((D.other_end_actual_same_lip_differential_exact_two_conormal_kernel).2 (writtenGenerator H.flow p z)).mpr base
  have extH:∃(V:Set E) (U Φ:E→ℂ),IsOpen V ∧ χ p∈V ∧ V⊆χ.target ∧
      (∀y∈V,1/4<(U y).re ∧ (1/2:ℝ)<1-f₀ y) ∧ ContDiffOn ℝ ∞ U V ∧ ContDiffOn ℝ ∞ Φ V ∧
      ContDiffOn ℝ ∞ (fun y=>Φ y/U y) V ∧ ContDiffOn ℝ ∞ (fun y=>2*Complex.normSq (U y)/(1-f₀ y)) V ∧
      ∀ᶠ q in 𝓝 p,q∈side → U (χ q)=(1-knActualRawPhysicalMarkedErnst H B q)/2 ∧ Φ (χ q)=c*knActualOriginalCoulombPotentialAt H B q:=by
    obtain ⟨side₁,V,U,Φ,_,_,_,pred₁,oV,inV,vTarget,bounds,S₁,S₂,S₃,S₄,ev⟩:=
      kn_actual_each_original_physical_bifurcation_side_from_the_same_raw_input_and_its_own_corner_room_has_smooth_true_Ernst_denominator_charge_quotient_and_mass_reciprocal_without_a_boundary_sign_or_value_register H B D c
    refine ⟨V,U,Φ,oV,inV,vTarget,bounds,S₁,S₂,S₃,S₄,?_⟩
    have src:χ.source∈𝓝 p:=(isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source p)
    have sm:ContinuousAt χ p:=(continuousOn_extChartAt p).continuousAt src
    filter_upwards [hPred,pred₁,src,sm.eventually (oV.mem_nhds inV)] with q oldSide newSide here inside
    intro belongs
    have e:χ.symm (χ q)=q:=χ.left_inv here
    have matchQ:=ev (χ q) ⟨inside,show χ.symm (χ q)∈side₁ from e.symm ▸ newSide.mpr (oldSide.mp belongs)⟩
    change U (χ q)=(1-knActualRawPhysicalMarkedErnst H B (χ.symm (χ q)))/2 ∧ Φ (χ q)=c*knActualOriginalCoulombPotentialAt H B (χ.symm (χ q)) at matchQ
    rwa [e] at matchQ
  refine ⟨extH,kt,future,D.same_box_actual_lip_center_is_spacelike,?_⟩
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
end
end EMClassification
#print axioms EMClassification.ClassificationInput.kn_actual_one_marked_original_bifurcation_side_produces_its_actual_Ernst_charge_and_inverse_Gauss_mass_continuations_and_the_four_physical_zero_mixed_rows_and_true_tangential_stationary_field_of_the_identical_edge
